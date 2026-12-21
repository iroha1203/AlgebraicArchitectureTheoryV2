import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelTables

/-!
# The rank-one cutoff and a change of state coordinate

The positive example negates the state coordinate of a loop which fixes
the free line. The negative example compares this loop to one which
kills the line, as in Example 23.11 for total rank one.

## Implementation notes

These calculations take place in the actual module-sheaf category
of Setting 23.7. Only the empty words occur in the two bounded word
modules at this rank. In particular the shifted map is indispensable,
even for the integer line.
-/

namespace SHIGURE.MinimalScheme.RankOneHankel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal

noncomputable section

/-- The one-sort, one-operation instance of Example 23.11 at rank one. -/
abbrev Loop (_ _ : Unit) := Unit

/-- The operation acts on a free line with identity input and observation. -/
def system (X : Scheme.{0}) (z : freeModule X 1 ⟶ freeModule X 1) :
    LinearSystem X Loop (fun _ => 1) (fun _ => 1) where
  carrier _ := freeModule X 1
  input _ := 𝟙 _
  operation _ := z
  observe _ := 𝟙 _

/-- Transport the identity loop by the negative identity of the free line. -/
def signedSystem (X : Scheme.{0}) :
    LinearSystem X Loop (fun _ => 1) (fun _ => 1) where
  carrier _ := freeModule X 1
  input _ := 𝟙 _ ≫ (-(𝟙 _))
  operation _ := (-(𝟙 _)) ≫ 𝟙 _ ≫ (-(𝟙 _))
  observe _ := (-(𝟙 _)) ≫ 𝟙 _

/-- On the line both identity actions leave every typed path unchanged. -/
private theorem signed_evaluate (X : Scheme.{0}) {s t} (w : Word Loop s t) :
    evaluate (signedSystem X) w = evaluate (system X (𝟙 _)) w := by
  induction w with
  | nil => rfl
  | snoc w e ih =>
    rw [evaluate_snoc, evaluate_snoc, ih]
    simp only [signedSystem, system, Category.id_comp, Preadditive.neg_comp_neg]

/-- The simultaneous change of signs cancels on the actual public values,
including the entries of the proposed table in Theorem 23.10. -/
theorem signed_table (X : Scheme.{0}) (d : ℕ) :
    publicTable (signedSystem X) d = publicTable (system X (𝟙 _)) d := by
  apply HankelTable.ext
  intro s t w hw
  rw [publicTable_entry, publicTable_entry, publicWord, publicWord, signed_evaluate]
  simp only [signedSystem, system, Category.id_comp, Category.comp_id, Preadditive.neg_comp,
    Preadditive.comp_neg, neg_neg]

/-- The free line over a nonzero ring has nonzero identity, by testing
the generating copy of the structure module on its unit section. -/
theorem line_nonzero (R : CommRingCat.{0}) [Nontrivial R] :
    (𝟙 (freeModule (Spec R) 1)) ≠ 0 := by
  let X := Spec R
  let U : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let i : U ⟶ freeModule X 1 := Sigma.ι (fun _ : ULift (Fin 1) => U) ⟨0⟩
  let p : freeModule X 1 ⟶ U := Sigma.desc (fun _ : ULift (Fin 1) => 𝟙 U)
  have hip : i ≫ p = 𝟙 U := Sigma.ι_desc _ _
  intro h
  have hU : 𝟙 U = 0 := by
    rw [← hip, ← Category.id_comp p, h, zero_comp, comp_zero]
  have h1 : (1 : Γ(X, ⊤)) = 0 :=
    congrArg (fun f : U ⟶ U => f.val.app (.op ⊤) (1 : Γ(X, ⊤))) hU
  have hR := congrArg (Scheme.ΓSpecIso R).hom h1
  simp only [map_one, map_zero, one_ne_zero] at hR

/-- At cutoff zero the bounded action of every loop consists of identities. -/
private theorem evaluate_short (X : Scheme.{0}) (z : freeModule X 1 ⟶ freeModule X 1)
    {s t} (w : Word Loop s t) (h : w.length ≤ 0) :
    evaluate (system X z) w = 𝟙 (freeModule X 1) := by
  cases w with
  | nil => rfl
  | snoc w e => exact (Nat.not_succ_le_zero _ h).elim

/-- The two unshifted Hankel maps agree at rank one despite the two distinct operations. -/
theorem unshifted_eq (X : Scheme.{0}) (s : Unit) :
    hankelMap (system X (𝟙 _)) s 0 = hankelMap (system X 0) s 0 := by
  apply Sigma.hom_ext
  intro w
  apply Pi.hom_ext
  intro v
  simp only [hankelMap, Category.assoc, boundedWordReachMap, Sigma.ι_desc_assoc,
    boundedObservationMap_π]
  rw [evaluate_short X (𝟙 _) w.1.2 w.2, evaluate_short X 0 w.1.2 w.2,
    evaluate_short X (𝟙 _) v.1.2 v.2, evaluate_short X 0 v.1.2 v.2]
  rfl

/-- One inserted letter distinguishes the two maps already over the integer spectrum. -/
theorem shifted_ne (R : CommRingCat.{0}) [Nontrivial R] :
    shiftedHankelMap (system (Spec R) (𝟙 _)) (s := ()) (t := ()) () 0 ≠
      shiftedHankelMap (system (Spec R) 0) (s := ()) (t := ()) () 0 := by
  let X := Spec R
  let w : ShortInputWord Loop () 0 := ⟨⟨(), .nil ()⟩, le_rfl⟩
  let v : ShortOutputWord Loop () 0 := ⟨⟨(), .nil ()⟩, le_rfl⟩
  intro h
  have hc := congrArg (fun k => wordColumn X (fun _ => 1) w ≫ k ≫
    wordRow X (fun _ => 1) v) h
  simp only [wordColumn, wordRow, shiftedHankelMap, Category.assoc,
    boundedWordReachMap, Sigma.ι_desc_assoc, Sigma.ι_desc, boundedObservationMap_π, w, v, evaluate_nil,
    system, Category.id_comp, Category.comp_id] at hc
  exact line_nonzero R hc

end

end SHIGURE.MinimalScheme.RankOneHankel
