import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalEndpoint

/-! # Theorem 10.8 with both conditions on primitive diagrams

## Implementation notes

The change and the evaluation record may use different shapes. The
evaluation functor receives the marked change. Its comparison square
is part of the input, not a claim that the conditional fiber descends.
-/

noncomputable section
namespace SHIGURE.RealizedLocal
open CategoryTheory ConstrainedChanges EvaluatedDescent PrimitiveLocal Reconstruction
universe u v w t i j
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]
universe m n
variable {K : Type m} [Category.{n} K]
  {H : Tests J} {P : J → ObjectProperty A} {Q : J → ObjectProperty B}
  {H' : Tests K} {V : K → ObjectProperty A} {W : K → ObjectProperty B}
  {R : A ⥤ B} [R.IsEquivalence]
  (h : Local (DiagramDescent.diagrams J R) (accepts H P) (accepts H Q))
  (k : Local (DiagramDescent.diagrams K R) (accepts H' V) (accepts H' W))
  (x : J) (a : Core A)
  {E : EndpointFiber (endpoint H P x) a ⥤ Record K A}
  {E' : EndpointFiber (endpoint H Q x) (R.core.obj a) ⥤ Record K B}
  (z : MarkedDescent.restrict (square h x) (Iso.refl (R.core.obj a)) ⋙ E' ≅
    E ⋙ DiagramDescent.diagrams K R)

/-- A compatible evaluation between primitive diagrams gives effective
descent of the conditional fiber, including every comparison. -/
theorem effective :
    (conditional h k (square h x) (Iso.refl (R.core.obj a)) z).IsEquivalence := by
  letI : R.core.IsEquivalence := (inferInstance : R.asEquivalence.core.functor.IsEquivalence)
  exact conditional_equiv h k (square h x) (Iso.refl (R.core.obj a)) z

end SHIGURE.RealizedLocal
