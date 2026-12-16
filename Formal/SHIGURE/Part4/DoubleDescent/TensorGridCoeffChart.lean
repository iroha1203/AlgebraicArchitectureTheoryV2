import Formal.SHIGURE.Part4.DoubleDescent.TensorGridTests

/-! # Coefficient descent on tensor declaration pieces in Theorem 10.6 -/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorAxis TensorBridge WholeContext.Presentation
open DomainCover.Nerve (flat_fst flat_snd)
attribute [local instance] flat_fst flat_snd flat_member
universe u v w t a b c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)

/-- Effective coefficient descent on any one piece with all domains. -/
theorem piece_equiv (V : DeclarationContext P) :
    (DomainCover.Nerve.compare (signature V) C).IsEquivalence :=
  DomainCover.Nerve.compare_equiv _ C

/-- The coefficient comparison on all declaration pieces. -/
def coeffChart : (retainedContext S P).Charts K ⥤ (horizontal C K).FullSubcategory :=
  Transition.Family.chart (fun i => source C (K.piece i))
    (fun i => target C (K.piece i))
    (fun i => DomainCover.Nerve.coherent (signature (K.piece i)) C)
    (fun i => DomainCover.Nerve.compare (signature (K.piece i)) C)

/-- Simultaneous effectivity and recovery of every compatible linear arrow. -/
theorem coeffChart_equiv : (coeffChart C K).IsEquivalence :=
  Transition.Family.chart_isEquivalence _ _ _ _ (fun i => piece_equiv C (K.piece i))

/-- On declaration intersections retain the raw transitions when comparing arrows. -/
def coeffOverlap := Transition.Family.overlap
    (fun z => source C (intersection K z)) (fun z => target C (intersection K z))
    (fun z => DomainCover.Nerve.compare (signature (intersection K z)) C ⋙
      (DomainCover.Nerve.coherent (signature (intersection K z)) C).ι)

/-- The coefficient comparison remains fully faithful with this target. -/
theorem coeffOverlap_fullyFaithful :
    (coeffOverlap C K).Full ∧ (coeffOverlap C K).Faithful := by
  apply Transition.Family.overlap_fullyFaithful
  intro z
  letI := piece_equiv C (intersection K z)
  exact ⟨inferInstance, inferInstance⟩

end SHIGURE.TensorGrid
