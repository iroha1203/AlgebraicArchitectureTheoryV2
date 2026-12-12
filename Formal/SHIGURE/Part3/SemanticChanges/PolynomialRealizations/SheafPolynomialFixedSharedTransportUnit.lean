import Formal.SHIGURE.Part3.SemanticChanges.FiberDataIsoConjugation
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientUnitComponent

/-! # Lift the native unit after transport in a strict fiber -/

noncomputable section
namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory

variable {C E : Type*} [Category* C] [Category* E]
variable (p : C ⥤ E) (F : C ⥤ C) (M : E ⥤ E) (commutes : p ⋙ M = F ⋙ p)
variable (d : E) (e : M.obj d ≅ d)
variable (lift : ∀ A : p.Fiber (M.obj d), Σ B : p.Fiber d, {v : A.val ≅ B.val //
  p.map v.hom ≫ eqToHom B.property = eqToHom A.property ≫ e.hom})
variable (unit : F ≅ 𝟭 C) (native : M.obj d ≅ d) (same : e = native)
variable (square : ∀ A : p.Fiber d,
  p.map (unit.hom.app A.val) ≫ eqToHom A.property =
    eqToHom ((transport p p F M commutes d).obj A).property ≫ native.hom)

/-- Transport in the native category and refix at the specified datum. The
original unit lifts because the two reduct squares have the same data map. -/
def transportRefixUnit :
    transport p p F M commutes d ⋙ conjugateFiberMaps p e lift ≅ 𝟭 (p.Fiber d) := by
  let T := transport p p F M commutes d
  let refix := Functor.isoWhiskerLeft T (conjugateFiberInclusion p e lift)
  let u := Functor.isoWhiskerLeft (Functor.Fiber.fiberInclusion (p := p) (S := d)) unit
  refine NatIso.ofComponents (fun A => ?_) ?_
  · let B := lift (T.obj A)
    exact compareFixedTargets p B.2.val (unit.app A.val) ((square A).trans
      ((congrArg (fun a : M.obj d ≅ d => eqToHom (T.obj A).property ≫ a.hom) same.symm).trans
        B.2.property.symm))
  · intro A B H
    exact Subtype.ext ((refix.symm ≪≫ u).hom.naturality H)

/-- Reading the lifted unit after the refix gives precisely the original unit. -/
theorem transportRefixUnit_readout (A : p.Fiber d) :
    let refix := Functor.isoWhiskerLeft (transport p p F M commutes d)
      (conjugateFiberInclusion p e lift)
    refix.hom.app A ≫ ((transportRefixUnit p F M commutes d e lift unit native same square).hom.app A).val =
      unit.hom.app A.val := by
  let r := (lift ((transport p p F M commutes d).obj A)).2.val
  change r.hom ≫ r.inv ≫ unit.hom.app A.val = _
  exact Iso.hom_inv_id_assoc r _

end SHIGURE.SemanticChanges.NativeFixedReduct
