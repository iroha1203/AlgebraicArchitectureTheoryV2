import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelExamples
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelShifts

/-!
# Testing the kernel and image conditions on two ports

The last paragraph of Theorem 23.10 compares the two complementary
rank-one diagonal projectors. Their shifted and unshifted entries come
from one proposed table. Both tests in Condition 2 fail for that table.
Keeping the first projector in both positions gives the positive test.
Allowing a different input and output port for the shifted entry also
lets the two tests be varied independently.

## Implementation notes

The coordinate arrows are defined by the actual free sheaf universal
property. The witnesses for failure of the kernel and image conditions
are the second input axis and the second output coordinate.
-/

namespace SHIGURE.MinimalScheme.DiagonalHankel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal RankOneHankel HankelTable

noncomputable section

variable (X : Scheme.{0})

/-- Insert the free line along the given coordinate axis. -/
def insert (i : Fin 2) : freeModule X 1 ⟶ freeModule X 2 :=
  Sigma.desc (fun _ : ULift (Fin 1) =>
    SheafOfModules.ιFree (R := X.ringCatSheaf) (⟨i⟩ : ULift (Fin 2)))

/-- Read one coordinate of the two-port free sheaf. -/
def read (i : Fin 2) : freeModule X 2 ⟶ freeModule X 1 :=
  Sigma.desc (fun j : ULift (Fin 2) => if j.down = i then
    SheafOfModules.ιFree (R := X.ringCatSheaf) (⟨0⟩ : ULift (Fin 1)) else 0)

/-- Insertion and projection give exactly the Kronecker pairing. -/
theorem insert_read (i j : Fin 2) :
    insert X i ≫ read X j = if i = j then 𝟙 _ else 0 := by
  apply Sigma.hom_ext (C := X.Modules)
  intro a
  have ha : a = (⟨0⟩ : ULift (Fin 1)) := Subsingleton.elim _ _
  subst a
  by_cases h : i = j <;>
    simp only [insert, read, SheafOfModules.ιFree, Sigma.ι_desc_assoc, Sigma.ι_desc,
      h, if_true, if_false, comp_zero]
  exact (Category.comp_id _).symm

/-- The empty path selects port `i` in both directions. The one-letter path
reads port `j` and writes port `k`, before imposing either shift condition. -/
def portTable (i j k : Fin 2) : HankelTable X Loop (fun _ => 2) (fun _ => 2) 0 where
  entry w _ := if w.length = 0 then read X i ≫ insert X i else read X j ≫ insert X k

/-- Diagonal specialization of the two-port table in Theorem 23.10. -/
def table (i j : Fin 2) : HankelTable X Loop (fun _ => 2) (fun _ => 2) 0 :=
  portTable X i j j

/-- The selected row in each input-word block. -/
def inputMap (s : Unit) (i : Fin 2) :
    boundedInputModule X Loop (fun _ => 2) s 0 ⟶ freeModule X 1 :=
  Sigma.desc fun _ => read X i

/-- The selected column in each output-word block. -/
def outputMap (s : Unit) (i : Fin 2) :
    freeModule X 1 ⟶ boundedOutputModule X Loop (fun _ => 2) s 0 :=
  Pi.lift fun _ => insert X i

/-- At rank one the first matrix is the prescribed unshifted projector. -/
theorem unshifted_ports (s : Unit) (i j k : Fin 2) :
    (portTable X i j k).hankelMap s = inputMap X s i ≫ outputMap X s i := by
  apply Sigma.hom_ext
  intro w
  apply Pi.hom_ext
  intro v
  rw [Category.assoc, Category.assoc, (portTable X i j k).hankelMap_component]
  have hw : (w.1.2.append v.1.2).length = 0 :=
    Nat.eq_zero_of_le_zero (append_length_le w v)
  simp only [portTable, hw, if_true, inputMap, outputMap, Category.assoc,
    Sigma.ι_desc_assoc, Pi.lift_π]

/-- The shifted matrix uses just the designated input and output ports. -/
theorem shifted_ports {s t} (e : Loop s t) (i j k : Fin 2) :
    (portTable X i j k).shiftedHankelMap e = inputMap X s j ≫ outputMap X t k := by
  apply Sigma.hom_ext
  intro w
  apply Pi.hom_ext
  intro v
  rw [Category.assoc, Category.assoc, (portTable X i j k).shiftedHankelMap_component]
  have hw : ((w.1.2.snoc e).append v.1.2).length ≠ 0 := by
    rw [Word.length_append]
    change w.1.2.length + 1 + v.1.2.length ≠ 0
    omega
  simp only [portTable, if_neg hw, inputMap, outputMap, Category.assoc,
    Sigma.ι_desc_assoc, Pi.lift_π]

/-- Empty-path factorization of the diagonal candidate. -/
theorem unshifted (s : Unit) (i j : Fin 2) :
    (table X i j).hankelMap s = inputMap X s i ≫ outputMap X s i :=
  unshifted_ports X s i j j

/-- One-letter factorization of the diagonal candidate. -/
theorem shifted {s t} (e : Loop s t) (i j : Fin 2) :
    (table X i j).shiftedHankelMap e = inputMap X s j ≫ outputMap X t j :=
  shifted_ports X e i j j

/-- Keeping the same diagonal entry gives a genuine positive test for both shift equations. -/
theorem same_shifts (i : Fin 2) : (table X i i).Shifts := by
  constructor
  · intro s t e
    cases s
    cases t
    rw [shifted, ← unshifted X () i i, kernel.condition]
  · intro s t e
    cases s
    cases t
    rw [shifted, ← unshifted X () i i]
    exact ⟨𝟙 _, Category.id_comp _⟩

/-- Reconstruction reproduces both entries of the positive table. -/
theorem same_reconstruct (i : Fin 2) :
    publicTable ((table X i i).reconstruct (same_shifts X i)) 0 = table X i i :=
  (table X i i).publicTable_reconstruct (same_shifts X i)

/-- Pair an empty-word column from port `j` with the input chosen at port `i`. -/
theorem inputMap_pair (s : Unit) (j i : Fin 2) :
    (insert X j ≫ wordColumn X (fun _ => 2) (emptyColumn Loop s 0)) ≫ inputMap X s i =
      if j = i then 𝟙 _ else 0 := by
  simp only [inputMap, wordColumn, Category.assoc, Sigma.ι_desc, insert_read]

/-- Pair the chosen output at port `i` with the empty-word row from port `k`. -/
theorem outputMap_pair (s : Unit) (i k : Fin 2) :
    outputMap X s i ≫ (wordRow X (fun _ => 2) (emptyRow Loop s 0) ≫ read X k) =
      if i = k then 𝟙 _ else 0 := by
  simp only [outputMap, wordRow, Pi.lift_π_assoc, insert_read]

/-- The empty word and the chosen axis split the input. -/
theorem inputMap_split (s : Unit) (i : Fin 2) :
    (insert X i ≫ wordColumn X (fun _ => 2) (emptyColumn Loop s 0)) ≫ inputMap X s i =
      𝟙 _ := by
  rw [inputMap_pair, if_pos rfl]

/-- The chosen axis of the empty row retracts the output. -/
theorem outputMap_split (s : Unit) (i : Fin 2) :
    outputMap X s i ≫ (wordRow X (fun _ => 2) (emptyRow Loop s 0) ≫ read X i) = 𝟙 _ := by
  rw [outputMap_pair, if_pos rfl]

/-- One nonzero pairing of a kernel vector with a functional killing the
target image separately refutes both shift equations. -/
private theorem both_fail {P Q W : X.Modules} (f g : P ⟶ Q) (u : W ⟶ P) (v : Q ⟶ W)
    (hu : u ≫ f = 0) (hv : f ≫ v = 0) (hn : u ≫ g ≫ v ≠ 0) :
    kernel.ι f ≫ g ≠ 0 ∧ ¬ ∃ j : image g ⟶ image f, j ≫ image.ι f = image.ι g := by
  constructor
  · intro hk
    apply hn
    rw [← kernel.lift_ι f u hu, Category.assoc, ← Category.assoc (kernel.ι f), hk,
      zero_comp, comp_zero]
  · rintro ⟨j, hj⟩
    have hzero : image.ι f ≫ v = 0 :=
      zero_of_epi_comp (factorThruImage f) (by rw [image.fac_assoc, hv])
    apply hn
    rw [← image.fac g, Category.assoc, ← hj, Category.assoc, hzero,
      comp_zero, comp_zero, comp_zero]

/-- Theorem 23.10, the complementary diagonal projectors over a nonzero ring.
The shifted map neither kills the kernel nor lands in the target image. -/
theorem complementary (R : CommRingCat.{0}) [Nontrivial R] :
    let a := table (Spec R) 0 1
    let e : Loop () () := ()
    kernel.ι (a.hankelMap ()) ≫ a.shiftedHankelMap (s := ()) (t := ()) e ≠ 0 ∧
      ¬ ∃ j : image (a.shiftedHankelMap (s := ()) (t := ()) e) ⟶ a.state (),
        j ≫ a.inclusion () = image.ι (a.shiftedHankelMap (s := ()) (t := ()) e) := by
  let X := Spec R
  let w := emptyColumn Loop () 0
  let v := emptyRow Loop () 0
  let u := insert X 1 ≫ wordColumn X (fun _ => 2) w
  let z := wordRow X (fun _ => 2) v ≫ read X 1
  apply both_fail X _ _ u z
  · rw [unshifted]
    simp only [u, wordColumn, inputMap, Category.assoc, Sigma.ι_desc_assoc]
    rw [← Category.assoc, insert_read, if_neg (by decide), zero_comp]
  · rw [unshifted]
    simp only [z, wordRow, outputMap, Category.assoc, Pi.lift_π_assoc]
    rw [insert_read, if_neg (by decide), comp_zero]
  · rw [shifted]
    simp only [u, z, wordColumn, wordRow, inputMap, outputMap, Category.assoc,
      Sigma.ι_desc_assoc, Pi.lift_π_assoc]
    rw [insert_read, if_pos rfl, Category.comp_id, insert_read, if_pos rfl]
    exact line_nonzero R

/-- The two-input, two-output candidate fails Condition 2. -/
theorem complementary_not_shifts (R : CommRingCat.{0}) [Nontrivial R] :
    ¬ (table (Spec R) 0 1).Shifts :=
  fun h => (complementary R).1 (h.kills (s := ()) (t := ()) ())

end

end SHIGURE.MinimalScheme.DiagonalHankel
