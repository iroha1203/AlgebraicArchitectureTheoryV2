import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientAssociativity
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientLeftUnit
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientRightUnit
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# The coefficient pseudofunctor on the rooted fixed tensor fibers

## Implementation notes

Assemble the coefficient action as Mathlib Cat-valued pseudofunctor on the locally discrete
under category. Its coherence laws are evaluated on the same native unit and tower; an
abstract existence statement would hide these comparisons.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory CategoryTheory.Bicategory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k}

/-- The fixed-theory coefficient pseudofunctor of Setting 7.1 for ordinary Tensor.
The named subsignature selects the shared primitives, and the given original datum
is extended along each object of Under R. Its comparisons are the native fixed
unit and tower. -/
def rootedCoefficientPseudofunctor (data : TensorStructure R K)
    (names : Subsignature K P.signature) :
    Pseudofunctor (LocallyDiscrete (Under R)) Cat := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun S => Cat.of (FixedModels names S.right (rootedData data S)))
    (fun f => (rootedCoefficient data names f).toCatHom)
    (fun S => Cat.Hom.isoMk (rootedCoefficientUnit data names S))
    (fun f g => Cat.Hom.isoMk (rootedCoefficientTower data names f g).symm) ?_ ?_ ?_
  · intro S T U V f g h
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    let first := (rootedCoefficient data names h).mapIso
      ((rootedCoefficientTower data names f g).app A)
    let second := (rootedCoefficientTower data names (f ≫ g) h).app A
    let third := (rootedCoefficientTower data names g h).app
      ((rootedCoefficient data names f).obj A)
    let fourth := (rootedCoefficientTower data names f (g ≫ h)).app A
    have assoc := rootedCoefficientTower_assoc data names f g h A
    change first.hom ≫ second.hom ≫ 𝟙 _ = third.hom ≫ fourth.hom at assoc
    have coherence : first.hom ≫ second.hom = third.hom ≫ fourth.hom :=
      (congrArg (fun a => first.hom ≫ a) (Category.comp_id second.hom)).symm.trans assoc
    change second.inv ≫ first.inv ≫ 𝟙 _ ≫ third.hom ≫ fourth.hom = 𝟙 _
    rw [Category.id_comp, ← coherence, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  · intro S T f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    let tower := (rootedCoefficientTower data names (𝟙 S) f).app A
    let unit := (rootedCoefficient data names f).mapIso
      ((rootedCoefficientUnit data names S).app A)
    have left := rootedCoefficientTower_left_unit data names f A
    change tower.hom ≫ 𝟙 _ = unit.hom at left
    have coherence : tower.hom = unit.hom := (Category.comp_id _).symm.trans left
    change tower.inv ≫ unit.hom ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id, ← coherence, Iso.inv_hom_id]
  · intro S T f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    let tower := (rootedCoefficientTower data names f (𝟙 T)).app A
    let unit := (rootedCoefficientUnit data names T).app ((rootedCoefficient data names f).obj A)
    have right := rootedCoefficientTower_right_unit data names f A
    change tower.hom ≫ 𝟙 _ = unit.hom at right
    have coherence : tower.hom = unit.hom := (Category.comp_id _).symm.trans right
    change tower.inv ≫ unit.hom ≫ 𝟙 _ = 𝟙 _
    calc
      _ = tower.inv ≫ unit.hom := congrArg (fun u => tower.inv ≫ u) (Category.comp_id unit.hom)
      _ = tower.inv ≫ tower.hom := congrArg (fun u => tower.inv ≫ u) coherence.symm
      _ = _ := tower.inv_hom_id

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
