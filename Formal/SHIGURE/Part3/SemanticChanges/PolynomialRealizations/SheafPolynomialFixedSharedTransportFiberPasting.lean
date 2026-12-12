import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedTransportTowerLaws

/-! # Associativity of comparisons in strict fibers

## Implementation notes

For Theorem 7.7, the inclusions identify the two paths after the same three
refixes. Keeping the functors and their comparisons as parameters lets us
identify the two evaluations of a composite before specializing to the
total categories of polynomial models. The cast and the native associativity
equation remain explicit so that the comparison uses the prescribed base
associator.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges
open NativeFixedReduct

/-- The two pastings determine the associator in the strict fiber.
Keep the functors abstract while identifying iterated evaluations with
evaluations of composites and fiber inclusions with projections.
API for associativityOfCoefficientSquares in Theorem 7.7. Its inputs are
the naturality and comparison squares of the original coefficient action. -/
theorem transportFiberPasting
    {E₀ E₁ E₂ E₃ D₀ D₂ D₃ C : Type*}
    [Category* E₀] [Category* E₁] [Category* E₂] [Category* E₃]
    [Category* D₀] [Category* D₂] [Category* D₃] [Category* C]
    {p : E₀ ⥤ D₀} {q : E₂ ⥤ D₂} {s : E₃ ⥤ D₃}
    {a : D₀} {b : D₂} {c : D₃}
    {F : E₀ ⥤ E₁} {G : E₁ ⥤ E₂} {H : E₂ ⥤ E₃}
    {FG : E₀ ⥤ E₂} {GH : E₁ ⥤ E₃} {L R : E₀ ⥤ E₃}
    {f : p.Fiber a ⥤ C} {g : C ⥤ q.Fiber b} {h : q.Fiber b ⥤ s.Fiber c}
    {fg : p.Fiber a ⥤ q.Fiber b} {gh : C ⥤ s.Fiber c}
    {l r : p.Fiber a ⥤ s.Fiber c}
    (A : p.Fiber a)
    (t : f ⋙ g ≅ fg) (u : fg ⋙ h ≅ l) (v : g ⋙ h ≅ gh) (w : f ⋙ gh ≅ r)
    (T : F ⋙ G ≅ FG) (U : FG ⋙ H ≅ L) (V : G ⋙ H ≅ GH) (W : F ⋙ GH ≅ R)
    (i : Functor.Fiber.fiberInclusion ⋙ (F ⋙ G) ≅ (f ⋙ g) ⋙ Functor.Fiber.fiberInclusion)
    (j : Functor.Fiber.fiberInclusion ⋙ H ≅ h ⋙ Functor.Fiber.fiberInclusion)
    (k : Functor.Fiber.fiberInclusion ⋙ L ≅ l ⋙ Functor.Fiber.fiberInclusion)
    (m : Functor.Fiber.fiberInclusion ⋙ R ≅ r ⋙ Functor.Fiber.fiberInclusion)
    (cast : l.obj A ⟶ r.obj A) (eq : R.obj A.val = L.obj A.val)
    (left : (H.map (i.hom.app A) ≫ j.hom.app (g.obj (f.obj A))) ≫
        (h.map (t.hom.app A)).val ≫ (u.hom.app A).val =
      H.map (T.hom.app A.val) ≫ U.hom.app A.val ≫ k.hom.app A)
    (right : (H.map (i.hom.app A) ≫ j.hom.app (g.obj (f.obj A))) ≫
        (v.hom.app (f.obj A)).val ≫ (w.hom.app A).val =
      V.hom.app (F.obj A.val) ≫ W.hom.app A.val ≫ m.hom.app A)
    (castSquare : k.hom.app A ≫ cast.val = eqToHom eq.symm ≫ m.hom.app A)
    (native : H.map (T.hom.app A.val) ≫ U.hom.app A.val =
      V.hom.app (F.obj A.val) ≫ W.hom.app A.val ≫ eqToHom eq) :
    h.map (t.hom.app A) ≫ u.hom.app A ≫ cast = v.hom.app (f.obj A) ≫ w.hom.app A :=
  Subtype.ext (transportTower_assoc (H.mapIso (i.app A) ≪≫ j.app (g.obj (f.obj A)))
    (h.map (t.hom.app A)).val (u.hom.app A).val (v.hom.app (f.obj A)).val (w.hom.app A).val
    (H.map (T.hom.app A.val)) (U.hom.app A.val) (V.hom.app (F.obj A.val)) (W.hom.app A.val)
    (k.hom.app A) (m.hom.app A) cast.val eq left right castSquare native)

end SHIGURE.PolynomialRealizations.FixedShared
