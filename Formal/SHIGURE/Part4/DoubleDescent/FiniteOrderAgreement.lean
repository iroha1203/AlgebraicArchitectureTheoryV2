import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderData

/-! # Compatibility of chart restrictions for finite descent

## Implementation notes

Comparisons of restrictions of a global object are given on chart
families. Test each of the original direction squares separately.
Only after these checks do they give a comparison on the category
with all descent conditions imposed.
-/

noncomputable section
namespace SHIGURE.Transition.FiniteOrder.Diagram
open CategoryTheory Residual
universe w u v a b k
variable {I : Type w} {A : Type a} [Category.{b} A] (X : Diagram.{w,u,v} I)
  (F G : A ⥤ X.Local)

/-- Standard comparison between the two restrictions at every chart. -/
structure Agreement where
  /-- Comparison of the underlying families. -/
  chart : F ⋙ X.chartsOf ≅ G ⋙ X.chartsOf
  /-- The comparison respects each direction's identification. -/
  square : ∀ Z i,
    (X.src i).map (chart.hom.app Z) ≫ (G.obj Z).obj.iso.hom i =
      (F.obj Z).obj.iso.hom i ≫ (X.tgt i).map (chart.hom.app Z)

variable {X F G}

/-- Promote the specified chart comparisons without changing any components. -/
def Agreement.iso (e : X.Agreement F G) : F ≅ G :=
  NatIso.ofComponents
    (fun Z => ObjectProperty.isoMk _
      (isoMk (e.chart.app Z) (funext (e.square Z))))
    (fun f => X.chartsOf.map_injective (e.chart.hom.naturality f))

/-- Each comparison is exactly the prescribed one on charts. -/
theorem Agreement.iso_app (e : X.Agreement F G) (Z : A) :
    (e.iso.hom.app Z).hom.app = e.chart.hom.app Z := rfl

/-- With no directions the chart comparison needs no further checks. -/
def emptyAgreement [IsEmpty I] (e : F ⋙ X.chartsOf ≅ G ⋙ X.chartsOf) :
    X.Agreement F G := ⟨e, fun _ i => isEmptyElim i⟩

end SHIGURE.Transition.FiniteOrder.Diagram
