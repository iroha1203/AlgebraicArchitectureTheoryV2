import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeColumnsExt

/-! # Transporting a retained comparison to the original common shape

## Implementation notes

Separate equalities of presentations from the action of each
comparison on labels and columns, as in Definition 8.5.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open RealizationFamilies PolynomialCandidateNativePins

variable {X : Scheme.{u}}
variable {A B C D A' B' C' D' : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (p : A = A') (q : B = B') (r : C = C') (t : D = D')

/-- Presentation map for Theorem 8.6. The two endpoint equalities from the common shape let one
compare native arrows in a single presentation. -/
def presentNativeArrow (f : A ⟶ B) : A' ⟶ B' := eqToHom p.symm ≫ f ≫ eqToHom q

/-- Base criterion for Theorem 8.6. Vertex theory identifications convert the prescribed base of a
presented arrow into the original commuting square of Definition 8.5. -/
theorem presentNativeArrow_base {L N : PolynomialTheory.{u}} (a : A.base = L) (b : B.base = N)
    (a' : L = A'.base) (b' : N = B'.base) (f : A ⟶ B) (u : L ⟶ N) :
    (presentNativeArrow p q f).base = eqToHom a'.symm ≫ u ≫ eqToHom b' ↔
      f.base ≫ eqToHom b = eqToHom a ≫ u := by
  cases p
  cases q
  cases a
  cases b
  simp only [presentNativeArrow, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transport lemma for Theorem 8.6. Returning an arrow over the specified representative to the
common shape supplies its required theory square. -/
theorem presentNativeArrow_square {L N : PolynomialTheory.{u}} (a : A.base = L) (b : B.base = N)
    (a' : L = A'.base) (b' : N = B'.base) (g : A' ⟶ B') (u : L ⟶ N)
    (h : g.base = eqToHom a'.symm ≫ u ≫ eqToHom b') :
    (presentNativeArrow p.symm q.symm g).base ≫ eqToHom b = eqToHom a ≫ u := by
  cases p
  cases q
  cases a
  cases b
  simpa only [presentNativeArrow, eqToHom_refl, Category.id_comp, Category.comp_id] using h

/-- Column transport for Theorem 8.6. The vertex identifications move the inclusion from
Construction 7.5 between the chosen shape presentations. -/
def presentNativeColumns (M : X.Modules) (ι : Points M C' → Points M A') :
    Points M C → Points M A :=
  PolynomialCandidateNativePins.map M (eqToHom p.symm) ∘ ι ∘
    PolynomialCandidateNativePins.map M (eqToHom r)

/-- Naturality lemma for Theorem 8.6. A square checked on the chosen representatives gives the
square on common-shape columns by cancellation of the vertex transports. -/
theorem presentNativeColumns_map (M : X.Modules) (ι : Points M C' → Points M A')
    (κ : Points M D' → Points M B') (f : A ⟶ B) (g : C' ⟶ D')
    (comm : ∀ x, κ (PolynomialCandidateNativePins.map M g x) =
      PolynomialCandidateNativePins.map M (presentNativeArrow p q f) (ι x)) (x : Points M C) :
    presentNativeColumns q t M κ
        (PolynomialCandidateNativePins.map M (presentNativeArrow r.symm t.symm g) x) =
      PolynomialCandidateNativePins.map M f (presentNativeColumns p r M ι x) := by
  cases p
  cases q
  cases r
  cases t
  simpa only [presentNativeArrow, presentNativeColumns, eqToHom_refl, Category.id_comp,
    Category.comp_id, PolynomialCandidateNativePins.map_id, Function.comp_apply, id_eq] using comm x

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
