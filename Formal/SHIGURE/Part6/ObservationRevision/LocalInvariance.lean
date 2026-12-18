import Formal.SHIGURE.Part6.ObservationRevision.ProductDecomposition
import Formal.SHIGURE.Part6.PartialPresentations.Supervaluation
import Formal.SHIGURE.Part6.PartialPresentations.PresentationCompletion

/-! # Possibilities and definite answers off the cone (Theorem 19.4)

## Implementation notes

No extension of a function on realized observations is needed. Lift
each observed tuple directly from the other endpoint. For a relation
table the output is the whole table, preserving correlations across
candidate tuples. The structural version uses exact coordinate images
of the completion families and does not require global injectivity.
-/

namespace SHIGURE.Observation.Revision

universe u v w t
variable {ι : Type u} {X : ι → Type v} {Z : Type w}
variable {S T : Set ((i : ι) → X i)} {W : Set ι}

/-- A projected tuple from either family can be realized in the other. -/
theorem image_subset_of_dependsOn {f : ((i : ι) → X i) → Z} (hf : DependsOn f W)
    (h : W.restrict '' S ⊆ W.restrict '' T) : f '' S ⊆ f '' T := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, he⟩ := h ⟨x, hx, rfl⟩
  exact ⟨y, hy, dependsOn_iff_factorsThrough.mp hf he⟩

namespace Endpoint

variable (P Q : Endpoint X) (hl : P.Local) (hk : Q.Local) (hp : P.solutions.Nonempty) (hq : Q.solutions.Nonempty)
variable (hw : W ⊆ (P.region Q)ᶜ)
include hl hk hp hq hw

/-- The possible outputs of any evaluation supported off the cone agree. -/
theorem possible_eq (f : ((i : ι) → X i) → Z) (hf : DependsOn f W) :
    f '' P.solutions = f '' Q.solutions := by
  have he := P.restrict_image_eq Q hl hk hp hq hw
  exact Set.Subset.antisymm (image_subset_of_dependsOn hf he.subset) (image_subset_of_dependsOn hf he.symm.subset)

/-- A single definite output at one endpoint is definite at the other. -/
theorem definite_iff (f : ((i : ι) → X i) → Z) (hf : DependsOn f W) (z) :
    (∀ x ∈ P.solutions, f x = z) ↔ ∀ x ∈ Q.solutions, f x = z := by
  have he := P.possible_eq Q hl hk hp hq hw f hf
  constructor
  · intro h x hx
    obtain ⟨y, hy, hyx⟩ := he.symm.subset ⟨x, hx, rfl⟩
    exact hyx.symm.trans (h y hy)
  · intro h x hx
    obtain ⟨y, hy, hyx⟩ := he.subset ⟨x, hx, rfl⟩
    exact hyx.symm.trans (h y hy)

/-- The entire three-valued classification is invariant, including unknown. -/
theorem value_eq (p : ((i : ι) → X i) → Prop) (h : DependsOn p W) :
    value P.solutions p = value Q.solutions p := by
  have ha := P.definite_iff Q hl hk hp hq hw p h True
  have hn := P.definite_iff Q hl hk hp hq hw p h False
  simp only [eq_iff_iff, iff_true, iff_false] at ha hn
  have hy := (value_yes hp p).trans (ha.trans (value_yes hq p).symm)
  have hf := (value_no hp p).trans (hn.trans (value_no hq p).symm)
  have h₁ := mt (value_none P.solutions p).mp (not_not.mpr hp)
  have h₂ := mt (value_none Q.solutions p).mp (not_not.mpr hq)
  clear ha hn hl hk hp hq hw h
  generalize value P.solutions p = a, value Q.solutions p = b at *
  cases a with
  | none => contradiction
  | some a =>
    cases b with
    | none => contradiction
    | some b => cases a <;> cases b <;> simp_all

/-- Each row is local. The possible sets of permitted candidate tuples
coincide, including correlations between entries. -/
theorem tables_eq {Y : Type w} (table : ((i : ι) → X i) → Set Y)
    (h : ∀ y, DependsOn (fun x => y ∈ table x) W) :
    table '' P.solutions = table '' Q.solutions :=
  P.possible_eq Q hl hk hp hq hw table fun {_ _} hxy =>
    Set.ext fun z => Iff.of_eq (h z hxy)

end Endpoint

/-- Structural form of the possible-value equality, using the representation
in Setting 19.3 and the nonempty completion families of Theorem 19.4. -/
theorem completion_image_eq {σ : Signature.{t}} {F : Frame σ} (A B : Presentation F)
    (P Q : Endpoint X) (hl : P.Local) (hk : Q.Local) (coord : World F → (i : ι) → X i)
    (ha : coord '' A.Comp = P.solutions) (hb : coord '' B.Comp = Q.solutions)
    (hne : A.Comp.Nonempty) (hne' : B.Comp.Nonempty)
    (hw : W ⊆ (P.region Q)ᶜ) (f : ((i : ι) → X i) → Z) (hf : DependsOn f W) :
    (f ∘ coord) '' A.Comp = (f ∘ coord) '' B.Comp := by
  have he := P.possible_eq Q hl hk (ha ▸ hne.image coord) (hb ▸ hne'.image coord) hw f hf
  rwa [← ha, ← hb, Set.image_image, Set.image_image] at he

end SHIGURE.Observation.Revision
