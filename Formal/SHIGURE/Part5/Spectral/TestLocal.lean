import Formal.SHIGURE.Part5.Spectral.TestRestriction

/-!
# 定理D.8・16.32　試験対象上の小 étale site からの関手

## Implementation notes

試験対象の間では、同じ基底射の上に異なる射があり得る。
標準射との合成も指定して強い Cartesian 性による一意性を使い、関手を構成する。
-/

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
  (Y : P.FullSubcategory) (U : Y.obj.base.Etale)

/-- 定理D.8 の制限への射の一意性。基底射と標準射との合成を両方指定する。 -/
theorem arrow_ext {Z : P.FullSubcategory} {p q : Z ⟶ restrict stable Y U}
    (base : p.hom.base = q.hom.base) (eq : p ≫ arrow stable Y U = q ≫ arrow stable Y U) :
    p = q := by
  letI := CoGrothendieck.isStronglyCartesian_homCartesianLift Y.obj.fiber (overBase U).hom
  letI : Functor.IsHomLift (CoGrothendieck.forget G) p.hom.base p.hom := .map p.hom
  letI : Functor.IsHomLift (CoGrothendieck.forget G) p.hom.base q.hom := base.symm ▸
    (show Functor.IsHomLift (CoGrothendieck.forget G) q.hom.base q.hom from .map q.hom)
  apply ObjectProperty.hom_ext
  exact Functor.IsStronglyCartesian.ext (CoGrothendieck.forget G) (overBase U).hom
    (CoGrothendieck.cartesianLift Y.obj.fiber (overBase U).hom) p.hom.base
    (ψ := p.hom) (ψ' := q.hom) (congrArg (fun a : Z ⟶ Y => a.hom) eq)

variable {U} {V : Y.obj.base.Etale}

/-- 定理D.8 の近傍間の射に沿う制限。 -/
def along (d : U ⟶ V) : restrict stable Y U ⟶ restrict stable Y V :=
  factor stable (arrow stable Y U) d.left d.w.symm

/-- 定理D.8 の近傍間の制限は元のスキーム射を持つ。 -/
theorem along_base (d : U ⟶ V) : (along stable Y d).hom.base = d.left :=
  factor_base _ _ _ _

/-- 定理D.8 の近傍間の制限は標準射と可換。 -/
theorem along_arrow (d : U ⟶ V) : along stable Y d ≫ arrow stable Y V = arrow stable Y U :=
  factor_arrow _ _ _ _

/-- 定理D.8 の小 étale site から試験対象の圏への関手。 -/
def localSite : Y.obj.base.Etale ⥤ P.FullSubcategory where
  obj := restrict stable Y
  map d := along stable Y d
  map_id A := by
    apply arrow_ext
    · rw [along_base]; rfl
    · rw [along_arrow, Category.id_comp]
  map_comp g h := by
    apply arrow_ext
    · change _ = (along stable Y g).hom.base ≫ (along stable Y h).hom.base
      rw [along_base, along_base, along_base]
      rfl
    · rw [along_arrow, Category.assoc, along_arrow, along_arrow]

/-- 定理D.8 の制限関手の射部分の計算則。 -/
theorem localSite_map (d : U ⟶ V) : (localSite stable Y).map d = along stable Y d := rfl

end SHIGURE.Diagnostic.Tests
