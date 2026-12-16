import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveComparison
import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveSupported

/-! # Declaration descent across a coefficient family in Theorem 10.6

Each coefficient chart may use a different carrier category, primitive
interpretation and family of tests. The declaration cover stays fixed.
-/

noncomputable section
namespace SHIGURE.Inclusion.Nerve
open CategoryTheory DeclFields DeclarationContext Transition.Family
universe w u v u' v' a b
variable {I : Type w} {P : PrimitivePresentation.{u}} {D : I → Type v}
  [∀ i, Category.{u'} (D i)] {R : ∀ i, Rules.{u,v,u',v'} P (D i)}
  {U : DeclarationContext P} (K : DeclarationCover U)
  {J : I → Type a} (L : ∀ i, J i → Condition (R i))
  (joint : ∀ i, SupportCover.Together K (fun j => (L i j).refs))

/-- The context comparisons at all the coefficient patches. -/
def contextFamily :=
  chart (fun i => source (presheaf (R i)) (Native.meets P) K.piece)
    (fun i => target (presheaf (R i)) (Native.meets P) K.piece)
    (fun i => supported (L i) K)
    (fun i => supportedComparison (L i) K (joint i))

/-- Joint support is used separately at each coefficient patch. -/
theorem contextFamily_equiv (M : ∀ i, Transport (R i)) :
    (contextFamily K L joint).IsEquivalence :=
  chart_isEquivalence _ _ _ _ (fun i => supportedComparison_equiv (L i) K (joint i) (M i))

end SHIGURE.Inclusion.Nerve
