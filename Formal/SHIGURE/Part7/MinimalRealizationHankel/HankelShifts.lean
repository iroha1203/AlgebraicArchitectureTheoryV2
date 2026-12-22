import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelTables

/-!
# The shift equations for a finite Hankel table

Condition 2 of Theorem 23.10 uses the actual kernels and images of
the maps assembled from the proposed finite table. No realization,
chosen basis, or rank hypothesis is needed to state the equations.

## Implementation notes

Work in the abelian category of module sheaves. The inclusion of
the shifted image is recorded by a factorization of its monomorphism.
Its witness is unique, since the target image arrow is monic. The
source kernel equation then allows descent from the input-word
coproduct via its coimage.
-/

namespace SHIGURE.MinimalScheme.HankelTable

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u} {X : Scheme.{u}}
variable {p q : S → ℕ} {d : ℕ}

/-- The bounded input-word summand for the empty path at a sort. -/
def emptyColumn (Op : S → S → Type u) (s : S) (d : ℕ) : ShortInputWord Op s d :=
  ⟨⟨s, .nil s⟩, Nat.zero_le _⟩

/-- The bounded output-word factor for the empty path at a sort. -/
def emptyRow (Op : S → S → Type u) (s : S) (d : ℕ) : ShortOutputWord Op s d :=
  ⟨⟨s, .nil s⟩, Nat.zero_le _⟩

variable (a : HankelTable X Op p q d)

/-- The state sheaf of Theorem 23.10 is the categorical image of the unshifted map. -/
abbrev state (s : S) : X.Modules := image (a.hankelMap s)

/-- The canonical epimorphism from input words to the reconstructed states. -/
abbrev projection (s : S) : boundedInputModule X Op p s d ⟶ a.state s :=
  factorThruImage (a.hankelMap s)

/-- The canonical monomorphism from states to the sheaf of short observations. -/
abbrev inclusion (s : S) : a.state s ⟶ boundedOutputModule X Op q s d :=
  image.ι (a.hankelMap s)

/-- Condition 2 of Theorem 23.10, expressed directly on kernels and subobjects.
The first equation makes an operation independent of the chosen representative.
The second places its value in the required target image. -/
structure Shifts : Prop where
  /-- The shifted map kills the source kernel. -/
  kills : ∀ {s t} (e : Op s t), kernel.ι (a.hankelMap s) ≫ a.shiftedHankelMap e = 0
  /-- The shifted image is a subobject of the target image. -/
  lands : ∀ {s t} (e : Op s t), ∃ j : image (a.shiftedHankelMap e) ⟶ a.state t,
    j ≫ a.inclusion t = image.ι (a.shiftedHankelMap e)

/-- Input is the empty column of the canonical quotient to the image. -/
def input (s : S) : freeModule X (p s) ⟶ a.state s :=
  wordColumn X p (emptyColumn Op s d) ≫ a.projection s

/-- Observation is the empty row of the inclusion of the image. -/
def observe (s : S) : a.state s ⟶ freeModule X (q s) :=
  a.inclusion s ≫ wordRow X q (emptyRow Op s d)

/-- The canonical image factorization of the unshifted map. -/
@[reassoc] theorem projection_inclusion (s : S) :
    a.projection s ≫ a.inclusion s = a.hankelMap s :=
  image.fac _

/-- Any epi-mono factorization of both maps through operations on the
same intermediate sheaves implies both conditions of Theorem 23.10. -/
theorem shifts_of_factorization {E : S → X.Modules}
    (r : ∀ s, boundedInputModule X Op p s d ⟶ E s)
    (o : ∀ s, E s ⟶ boundedOutputModule X Op q s d)
    (T : ∀ {s t}, Op s t → (E s ⟶ E t))
    (hr : ∀ s, Epi (r s)) (ho : ∀ s, Mono (o s))
    (hf : ∀ s, r s ≫ o s = a.hankelMap s)
    (hg : ∀ {s t} (e : Op s t), r s ≫ T e ≫ o t = a.shiftedHankelMap e) :
    a.Shifts := by
  constructor
  · intro s t e
    letI := ho s
    have hz : kernel.ι (a.hankelMap s) ≫ r s = 0 := by
      apply (cancel_mono (o s)).1
      rw [Category.assoc, hf, kernel.condition, zero_comp]
    rw [← hg, ← Category.assoc, hz, zero_comp]
  · intro s t e
    letI := hr t
    letI := ho t
    letI : StrongEpi (r t) := strongEpi_of_epi _
    let i := image.isoStrongEpiMono (r t) (o t) (hf t)
    let F : MonoFactorisation (a.shiftedHankelMap e) := {
      I := E t
      e := r s ≫ T e
      m := o t
      fac := by rw [Category.assoc, hg] }
    refine ⟨image.lift F ≫ i.hom, ?_⟩
    rw [Category.assoc]
    have h : i.hom ≫ a.inclusion t = o t := image.isoStrongEpiMono_hom_comp_ι _ _ _
    rw [h]
    exact image.lift_fac F

variable {a}

/-- The image inclusion gives a lift of the shifted map, and killing the
kernel makes that lift descend through the canonical coimage quotient. -/
theorem Shifts.exists_operation (h : a.Shifts) {s t : S} (e : Op s t) :
    ∃ T : a.state s ⟶ a.state t, a.projection s ≫ T ≫ a.inclusion t = a.shiftedHankelMap e := by
  obtain ⟨j, hj⟩ := h.lands e
  let k := factorThruImage (a.shiftedHankelMap e) ≫ j
  have hk : k ≫ a.inclusion t = a.shiftedHankelMap e := by
    unfold k
    rw [Category.assoc, hj, image.fac]
  have hz : kernel.ι (a.hankelMap s) ≫ k = 0 := by
    apply (cancel_mono (a.inclusion t)).1
    rw [Category.assoc, hk, h.kills, zero_comp]
  refine ⟨(Abelian.coimageIsoImage' (a.hankelMap s)).inv ≫
    cokernel.desc (kernel.ι (a.hankelMap s)) k hz, ?_⟩
  rw [← Category.assoc, ← Category.assoc, projection,
    Abelian.factorThruImage_comp_coimageIsoImage'_inv, cokernel.π_desc, hk]

/-- The operation on the image induced by Condition 2. -/
def Shifts.operation (h : a.Shifts) {s t : S} (e : Op s t) : a.state s ⟶ a.state t :=
  Classical.choose (h.exists_operation e)

/-- On every representative the operation acts by the shifted map. -/
@[reassoc] theorem Shifts.operation_fac (h : a.Shifts) {s t : S} (e : Op s t) :
    a.projection s ≫ h.operation e ≫ a.inclusion t = a.shiftedHankelMap e :=
  Classical.choose_spec (h.exists_operation e)

/-- The operation on the image is independent of any choices in the factorization. -/
theorem Shifts.operation_unique (h : a.Shifts) {s t : S} (e : Op s t)
    (T : a.state s ⟶ a.state t) (hT : a.projection s ≫ T ≫ a.inclusion t = a.shiftedHankelMap e) :
    T = h.operation e := by
  apply (cancel_mono (a.inclusion t)).1
  apply (cancel_epi (a.projection s)).1
  rw [hT, h.operation_fac]

variable (a)

/-- The reconstructed system has state sheaves equal to the actual images.
Its only input beyond the proposed entries is the kernel and image test. -/
def reconstruct (h : a.Shifts) : LinearSystem X Op p q where
  carrier := a.state
  input := a.input
  operation e := h.operation e
  observe := a.observe


/-- Pack a path as one of the short columns. -/
abbrev shortInput {s t : S} (w : Word Op s t) (hw : w.length ≤ d) :
    ShortInputWord Op t d := ⟨⟨s, w⟩, hw⟩

/-- Pack a path as one of the short rows. -/
abbrev shortOutput {s t : S} (v : Word Op s t) (hv : v.length ≤ d) :
    ShortOutputWord Op s d := ⟨⟨t, v⟩, hv⟩

/-- On short columns inserting a letter at the cut is the same as extending the input path. -/
theorem column_shift {s t z : S} (w : Word Op s t) (e : Op t z) (hw : w.length < d) :
    wordColumn X p (shortInput w hw.le) ≫ a.shiftedHankelMap e =
      wordColumn X p (shortInput (w.snoc e) hw) ≫ a.hankelMap z := by
  apply Pi.hom_ext
  intro v
  rw [Category.assoc, Category.assoc]
  exact (a.shiftedHankelMap_component e (shortInput w hw.le) v).trans
    (a.hankelMap_component (shortInput (w.snoc e) hw) v).symm

/-- Equal paths determine equal values even when the length bounds have different proofs. -/
private theorem entry_congr {s t : S} {w v : Word Op s t}
    {hw : w.length ≤ 2 * d + 1} {hv : v.length ≤ 2 * d + 1} (h : w = v) :
    a.entry w hw = a.entry v hv := by
  subst v
  rfl

/-- The path obtained by inserting an operation at the beginning of an output path. -/
abbrev prepend {s t z : S} (e : Op s t) (v : Word Op t z) : Word Op s z :=
  (Word.snoc (Word.nil s) e).append v

/-- Prepending one operation increases the length by one. -/
theorem length_prepend {s t z : S} (e : Op s t) (v : Word Op t z) :
    (prepend e v).length = v.length + 1 := by
  rw [prepend, Word.length_append]
  exact Nat.add_comm 1 _

/-- On short rows the inserted letter can be moved into the output path. -/
theorem row_shift {s t z : S} (e : Op s t) (v : Word Op t z) (hv : v.length < d) :
    a.shiftedHankelMap e ≫ wordRow X q (shortOutput v hv.le) =
      a.hankelMap s ≫ wordRow X q
        (shortOutput (prepend e v) (show (prepend e v).length ≤ d from by
          rw [length_prepend]; exact hv)) := by
  apply Sigma.hom_ext
  intro w
  rw [a.shiftedHankelMap_component, a.hankelMap_component]
  exact a.entry_congr (Word.append_assoc w.1.2 (Word.snoc (Word.nil s) e) v)

/-- The columns of the reconstructed reach map are the generators of the image. -/
theorem input_evaluate (h : a.Shifts) {s t : S} (w : Word Op s t) (hw : w.length ≤ d) :
    a.input s ≫ evaluate (a.reconstruct h) w =
      wordColumn X p (shortInput w hw) ≫ a.projection t := by
  induction w with
  | nil => exact Category.comp_id (a.input s)
  | @snoc t z w e ih =>
    have hw' : w.length < d := hw
    rw [evaluate_snoc, ← Category.assoc, ih hw'.le]
    apply (cancel_mono (a.inclusion z)).1
    change ((_ ≫ a.projection t) ≫ h.operation e) ≫ _ = _
    rw [Category.assoc, Category.assoc, h.operation_fac, Category.assoc,
      a.projection_inclusion]
    exact a.column_shift w e hw'

/-- The reconstructed bounded reach map is precisely the canonical image quotient. -/
theorem reach_reconstruct (h : a.Shifts) (s : S) :
    boundedWordReachMap (a.reconstruct h) s d = a.projection s := by
  apply Sigma.hom_ext
  intro w
  rw [ι_boundedWordReachMap]
  exact a.input_evaluate h w.1.2 w.2

/-- The reconstructed observation rows recover the image coordinates.
Reversing the path lets induction move the first operation into the cut. -/
private theorem reverse_evaluate_observe (h : a.Shifts) {s t : S}
    (v : Word (fun i j => Op j i) t s) (hv : v.reverse.length ≤ d) :
    evaluate (a.reconstruct h) v.reverse ≫ a.observe t =
      a.inclusion s ≫ wordRow X q (shortOutput v.reverse hv) := by
  induction v with
  | nil => exact Category.id_comp (a.observe t)
  | @snoc s z v e ih =>
    have hv' : v.reverse.length < d := by
      change (prepend e v.reverse).length ≤ d at hv
      rw [length_prepend] at hv
      exact hv
    rw (occs := .pos [1]) [Word.reverse_snoc]
    rw [evaluate_append, Category.assoc, ih hv'.le,
      evaluate_snoc, evaluate_nil, Category.id_comp]
    apply (cancel_epi (a.projection z)).1
    change a.projection z ≫ h.operation e ≫ a.inclusion s ≫ _ = _
    rw [h.operation_fac_assoc, a.projection_inclusion_assoc]
    exact a.row_shift e v.reverse hv'

/-- The reconstructed bounded observation map is the canonical image inclusion. -/
theorem observation_reconstruct (h : a.Shifts) (s : S) :
    boundedObservationMap (a.reconstruct h) s d = a.inclusion s := by
  apply Pi.hom_ext
  intro v
  rw [boundedObservationMap_π]
  have he := a.reverse_evaluate_observe h v.1.2.reverse
  rw [Word.reverse_reverse] at he
  exact he v.2

/-- All specified entries, including length `2*d + 1`, are reproduced by the
system reconstructed from the image and the two shift equations. -/
theorem publicTable_reconstruct (h : a.Shifts) : publicTable (a.reconstruct h) d = a := by
  apply ext_of_hankel
  · intro s
    refine (publicTable_hankelMap (a.reconstruct h) s d).trans ?_
    exact (congrArg₂ (· ≫ ·) (a.reach_reconstruct h s)
      (a.observation_reconstruct h s)).trans (a.projection_inclusion s)
  · intro s t e
    refine (publicTable_shiftedHankelMap (a.reconstruct h) e d).trans ?_
    exact (congrArg₂ (fun r o => r ≫ h.operation e ≫ o)
      (a.reach_reconstruct h s) (a.observation_reconstruct h t)).trans (h.operation_fac e)

end

end SHIGURE.MinimalScheme.HankelTable
