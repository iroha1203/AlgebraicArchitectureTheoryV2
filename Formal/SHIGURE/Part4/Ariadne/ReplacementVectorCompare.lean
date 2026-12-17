import Formal.SHIGURE.Part4.Ariadne.ReplacementVectorLaws
import Formal.SHIGURE.Part4.Ariadne.ReplacementVectorRead

/-! # Testing actual prescribed affine overlap values -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open Quiver AffineTower CategoryTheory
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,r,s} V} {D : Layout K}
  {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  {R : Edge V → (A ≃ᵃ[k] A)} {c : K.F → A} {S : Set D.Candidate}
  {Y : Type i} [Quiver.{j} Y] {T : Cells Y} {M : Layout T}
  {Q : Edge Y → (A ≃ᵃ[k] A)} {d : T.F → A}
  {U W : Closed T} {σ : Set M.Candidate}

variable (C : Common D R c S M Q d σ U W)
  (P : Edge Y → (A ≃ᵃ[k] A))
  (a : ∀ f, (word Q (T.left f)).linear = (word Q (T.right f)).linear)
local notation "H" => frame P Q T d a
local notation "J" => U.inter W
variable {Y' : Type*} [Quiver Y'] {T' : Cells Y'} {M' : Layout T'}
  {Q' : Edge Y' → (A ≃ᵃ[k] A)} {d' : T'.F → A}
  {U' W' : Closed T'} {σ' : Set M'.Candidate}
  (C' : Common D R c S M' Q' d' σ' U' W')
  (P' : Edge Y' → (A ≃ᵃ[k] A))
  (a' : ∀ f, (word Q' (T'.left f)).linear = (word Q' (T'.right f)).linear)
  (L : Edge V → (A ≃ᵃ[k] A))
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
local notation "H₂" => frame P' Q' T' d' a'
local notation "lhsRel" => inside M H σ U W (vector C P a)
local notation "rhsRel" => inside M' H₂ σ' U' W' (vector C' P' a')

/-- Equality of the external and internal shared relations is sufficient
for the two full presentations to have the same existence answer. -/
theorem vector_compare (b : Closed.Covers (Mayer.pieces U W))
    (b' : Closed.Covers (Mayer.pieces U' W'))
    (h : Set.range lhsRel = Set.range rhsRel)
    (e : Set.range (exterior M H σ U W (vector C P a)) =
      Set.range (exterior M' H₂ σ' U' W' (vector C' P' a'))) :
    Nonempty (Repair H M σ) ↔ Nonempty (Repair H₂ M' σ') := by
  rw [vector_exists C P a b,vector_exists C' P' a' b',h,e]

/-- The converse uses genuine repairs of the shared presentation to
construct the point environments, without assuming range inclusion. -/
theorem vector_detect {E : Type*} {B : E → Type*} (ext : ∀ i, B i → Edge V → A)
    (pins : ∀ q : Repair (frame L R K c align) D S, ∃ i,
      Set.range (ext i) = Set.range (Pin.output D L R c align q)) :
    Set.range lhsRel = Set.range rhsRel ↔ ∀ i,
      (Set.range lhsRel ∩ Set.range (ext i)).Nonempty ↔
      (Set.range rhsRel ∩ Set.range (ext i)).Nonempty :=
  affine M H σ U W M' H₂ σ' U' W' D L R c align (vector C P a) (vector C' P' a') ext
    (vector_inside C P a L align) (vector_inside C' P' a' L align) pins

/-- In particular the tests can be the actual strict pairs of allowed
internal repairs and repairs of the point environments. -/
theorem vector_points :
    Set.range lhsRel = Set.range rhsRel ↔ ∀ q : Repair (frame L R K c align) D S,
      Nonempty (Pin.Join lhsRel (Pin.output D L R c align q)) ↔
      Nonempty (Pin.Join rhsRel (Pin.output D L R c align q)) :=
  Pin.detect D L R c align _ lhsRel rhsRel (Pin.output D L R c align (S := S))
    (vector_inside C P a L align) (vector_inside C' P' a' L align) fun q => ⟨q,rfl⟩

end SHIGURE.Ariadne.Replacement
