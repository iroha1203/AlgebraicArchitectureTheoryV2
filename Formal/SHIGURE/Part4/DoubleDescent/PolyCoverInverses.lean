import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverGluing

/-! # Local inverses of linear state maps in Theorem 10.3 -/

noncomputable section
namespace SHIGURE.PolyCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeDescent PolynomialRealizations RealizationFamilies
universe u v
variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  {A B : Data E rank d cover} (m : A ⟶ B)

/-- Invertibility of the recovered state map is detected on the
original chart maps, including the given endpoint identifications. -/
theorem globalMap_isIso_iff :
    IsIso (globalMap E rank d cover m) ↔ ∀ i, IsIso (m.hom.hom i) := by
  refine Iff.trans ?_ (CoeffPairs.isIso_iff m)
  constructor
  · intro h
    exact IsIso.of_isIso_fac_left (globalMap_square E rank d cover m).symm
  · intro h
    letI := comparisonIsEquivalence E rank d cover
    haveI : IsIso ((comparison E rank d cover).map (globalMap E rank d cover m)) :=
      IsIso.of_isIso_fac_right (globalMap_square E rank d cover m)
    exact isIso_of_reflects_iso _ (comparison E rank d cover)

/-- The global inverse has the required local inverses in the
coordinates used to recover the original arrow. -/
theorem inverse_square (h : ∀ i, IsIso (m.hom.hom i)) (i : cover.I₀) :
    letI := (globalMap_isIso_iff E rank d cover m).mpr h
    letI := h i
    (inv (globalMap E rank d cover m)).pullback (cover.f i) ≫
        (effective E rank d cover A).hom.hom.hom i =
      (effective E rank d cover B).hom.hom.hom i ≫ inv (m.hom.hom i) := by
  letI := (globalMap_isIso_iff E rank d cover m).mpr h
  letI := h i
  apply (cancel_mono (m.hom.hom i)).mp
  rw [Category.assoc, ← globalMap_app, ← Category.assoc, Category.assoc
    ((effective E rank d cover B).hom.hom.hom i), IsIso.inv_hom_id, Category.comp_id]
  let F := sheafPolynomialModelPullback (T := equationTheory E) (n := rank) (d := d) (cover.f i)
  have eq : F.map (inv (globalMap E rank d cover m)) ≫ F.map (globalMap E rank d cover m) = 𝟙 _ := by
    rw [← F.map_comp, IsIso.inv_hom_id, F.map_id]
  exact (congrArg (· ≫ (effective E rank d cover B).hom.hom.hom i) eq).trans (Category.id_comp _)

end SHIGURE.PolyCover
