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

/-- API for Theorem 8.6. Present an arrow at the endpoints selected
by the original common-shape equalities of Definition 8.5. -/
def presentNativeArrow (f : A ⟶ B) : A' ⟶ B' := eqToHom p.symm ≫ f ≫ eqToHom q

/-- API for Theorem 8.6. Under the vertex theory identifications of
Definition 8.5, representing the same theory arrow in a different
shape presentation is equivalent to the original base square. -/
theorem presentNativeArrow_base {L N : PolynomialTheory.{u}} (a : A.base = L) (b : B.base = N)
    (a' : L = A'.base) (b' : N = B'.base) (f : A ⟶ B) (u : L ⟶ N) :
    (presentNativeArrow p q f).base = eqToHom a'.symm ≫ u ≫ eqToHom b' ↔
      f.base ≫ eqToHom b = eqToHom a ≫ u := by
  cases p
  cases q
  cases a
  cases b
  simp only [presentNativeArrow, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- API for Theorem 8.6. A restricted arrow constructed over the
original representative returns to the prescribed theory square
of Definition 8.5 in the common shape. -/
theorem presentNativeArrow_square {L N : PolynomialTheory.{u}} (a : A.base = L) (b : B.base = N)
    (a' : L = A'.base) (b' : N = B'.base) (g : A' ⟶ B') (u : L ⟶ N)
    (h : g.base = eqToHom a'.symm ≫ u ≫ eqToHom b') :
    (presentNativeArrow p.symm q.symm g).base ≫ eqToHom b = eqToHom a ≫ u := by
  cases p
  cases q
  cases a
  cases b
  simpa only [presentNativeArrow, eqToHom_refl, Category.id_comp, Category.comp_id] using h

/-- API for Theorem 8.6. The context embedding of columns in
Construction 7.5 is read through the given shape presentations. -/
def presentNativeColumns (M : X.Modules) (ι : Points M C' → Points M A') :
    Points M C → Points M A :=
  PolynomialCandidateNativePins.map M (eqToHom p.symm) ∘ ι ∘
    PolynomialCandidateNativePins.map M (eqToHom r)

/-- API for Theorem 8.6. A commuting square of the original columns
is unchanged by the shape equalities in Definition 8.5. -/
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
