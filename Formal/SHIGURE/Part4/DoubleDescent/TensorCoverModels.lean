import Formal.SHIGURE.Part2.Families.SchemeRealizations
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsEquivalence

/-!
# Quasi-coherent tensor primitives over schemes (Setting 10.1)

## Implementation notes

Only the carrier sheaves need to be quasi-coherent. Use the category
underlying the constructions of Chapter 6, before choosing ranks or
Law presentations. Its pullbacks already include the comparison for
each finite input tensor, including the unit for specified elements.
The coherence maps are therefore checked on carriers as in Chapter 6.
-/

noncomputable section
namespace SHIGURE.TensorCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor Opposite SchemeDescent RealizationFamilies
universe u v
variable {sig : Signature.{u}} {X Y Z : Scheme.{u}}

/-- Pullback of the tensor structures of Setting 10.1 with arbitrary
quasi-coherent carriers, before the extra domain and Law conditions. -/
def models (sig : Signature.{u}) :
    Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1} := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (QuasiCoherentSchemeTensorStructure X.unop sig))
    (fun f => (schemeStructurePullbackFunctor f.unop).toCatHom)
    (fun X => Cat.Hom.isoMk (schemeStructurePullbackId X.unop))
    (fun f g => Cat.Hom.isoMk (schemeStructurePullbackComp f.unop g.unop).symm)
    ?_ ?_ ?_
  · intro W X Y Z f g h
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
      Cat.associator_hom_app, Cat.eqToHom_app]
    apply ObjectProperty.hom_ext
    apply SchemeTensorStructure.Hom.ext
    intro s
    have coherence := congrArg (fun η => η.app (A.obj.carrier s))
      (Scheme.Modules.pseudofunctor_associativity h.unop g.unop f.unop)
    simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.associator_hom_app, eqToHom_app] using coherence
  · intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app, Cat.eqToHom_app]
    apply ObjectProperty.hom_ext
    apply SchemeTensorStructure.Hom.ext
    intro s
    have coherence := congrArg (fun η => η.app (A.obj.carrier s))
      (Scheme.Modules.pseudofunctor_left_unitality f.unop)
    simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
      eqToHom_app] using coherence
  · intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app, Cat.eqToHom_app]
    apply ObjectProperty.hom_ext
    apply SchemeTensorStructure.Hom.ext
    intro s
    have coherence := congrArg (fun η => η.app (A.obj.carrier s))
      (Scheme.Modules.pseudofunctor_right_unitality f.unop)
    simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      eqToHom_app] using coherence

/-- The all-test presentation used in the proof of effective descent. -/
abbrev Tests (sig : Signature.{u}) (cover : FppfCover.{u,v} X) :=
  (models sig).DescentData cover.f

/-- The actual comparison on the covering family before evaluation at pairs. -/
abbrev comparison (sig : Signature.{u}) (cover : FppfCover.{u,v} X) :=
  (models sig).toDescentData cover.f

/-- All local maps are the original pullbacks on the carrier sheaves. -/
theorem comparison_map (cover : FppfCover.{u,v} X)
    {A B : QuasiCoherentSchemeTensorStructure X sig} (h : A ⟶ B)
    (i : cover.I₀) (s : sig.SortType) :
    (((comparison sig cover).map h).hom i).hom.onSort s =
      (Scheme.Modules.pullback (cover.f i)).map (h.hom.onSort s) := rfl

end SHIGURE.TensorCover
