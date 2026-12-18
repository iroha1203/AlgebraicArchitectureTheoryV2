import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionEndpoint

/-! # Global solutions on fixed carriers in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Opposite Queries
variable {I : Type w} [Category.{z} I] {F : Iᵒᵖ ⥤ Type t} [IsFiltered I]
  [∀ i, Nonempty (F.obj i)] [∀ i, Finite (F.obj i)]
  {T : Theory.{u}} {X : T.signature.SortType → Type u}
  {S : I → Set (Input (sig := T.signature) X)}
  (r : Records F Answer S) (cov : ∀ k, ∃ i, k ∈ S i)

include cov in
/-- If all coherent readings pass the finite evidence tests, some
section gives a model realizing every one of its recorded answers. -/
theorem Records.model
    (tests : ∀ x : F.sections, ∀ l (e : Assignment X (T.law l).context) i,
      verified (supplied (r.sheet x i)) (T.law l).input e →
      ∃ j, Nonempty (i ⟶ j) ∧ verified (supplied (r.sheet x j)) (T.law l).conclusion e) :
    ∃ x : F.sections, ∃ A : Model T, ∃ h : A.obj.carrier = X,
      ∀ i k (p : k ∈ S i),
        (h ▸ read A.obj : Table (sig := T.signature) X) k = r.sheet x i k p := by
  obtain ⟨x⟩ := (compatible F).to_subtype
  let A : Endpoint F T X := ⟨S,r,cov,tests⟩
  exact ⟨x,A.build x,rfl,A.realizes x⟩

end SHIGURE.Solutions
