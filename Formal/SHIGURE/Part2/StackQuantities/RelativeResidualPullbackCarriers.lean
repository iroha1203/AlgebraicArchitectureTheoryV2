import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualTransport
import Formal.SHIGURE.Part2.Schemes.AffinePullbackSectionsMonoidal

/-! # Original affine primitive carriers under structural pullback

The coefficient tower follows the original map to `Spec k`. Primitive
module carriers use actual quasi-coherent pullback sections followed by the
original Cartesian transition. Pulled set charts keep their named labels.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualPullbackCarriers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualTransport
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k}

/-- Compatibility of the actual structure maps gives the coefficient tower
on every pair of related affine opens. -/
theorem affineAlgebra_pullbackTower (compatible : B.BaseCompatible)
    {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T' V
    letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
      (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    IsScalarTower k Γ(T.base, U.1) Γ(T'.base, V.1) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T' V
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
    (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  have top : (B.baseMap T').appTop = (B.baseMap T).appTop ≫ f.base.appTop := by
    rewrite [← compatible f]
    rfl
  have sections :
      T.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op ≫
        f.base.appLE U.1 V.1 inside =
      f.base.appTop ≫ T'.base.presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op := by
    change _ = f.base.app ⊤ ≫ _
    rewrite [Scheme.Hom.map_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
    rfl
  have normalized :
      (B.baseMap T').appTop ≫ T'.base.presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op =
      (B.baseMap T).appTop ≫
        T.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op ≫
          f.base.appLE U.1 V.1 inside := by
    rewrite [top, Category.assoc, sections]
    rfl
  apply IsScalarTower.of_algebraMap_eq'
  change (T'.base.presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom.comp
      ((B.baseMap T').appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom) =
    (f.base.appLE U.1 V.1 inside).hom.comp
      ((T.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom.comp
        ((B.baseMap T).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom))
  exact congrArg (fun q : Γ(Spec (CommRingCat.of k), ⊤) ⟶ Γ(T'.base, V.1) =>
    q.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom) normalized

/-- The primitive module comparison is the actual affine pullback comparison
and the original Cartesian transition; named set labels are retained. -/
def affinePullbackCarrierIso (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
      (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    CarrierIso ((B.affineCarriers T c U).baseChange Γ(T'.base, V.1))
      (B.affineCarriers T' (pullbackCommonChart admissible f c) V) := by
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
    (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  refine { moduleIso := fun s => ?_, setIso := fun _ => LinearEquiv.refl Γ(T'.base, V.1) _ }
  haveI : IsIso ((B.moduleCarrier s).transition f) := (admissible.1 s).2.1 f
  exact (affinePullbackSectionsEquiv f.base ((B.moduleCarrier s).module T)
    ((admissible.1 s).1 T) U V inside).trans
      (((SheafOfModules.evaluation T'.base.ringCatSheaf (op V.1)).mapIso
        (asIso ((B.moduleCarrier s).transition f))).toLinearEquiv)

/-- A unit tensor is sent to the original primitive transition applied to
its actual affine pullback section. -/
theorem affinePullbackCarrierIso_module_unit (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1)
    (s : B.ModuleSort) (x : ((B.moduleCarrier s).module T).val.obj (op U.1)) :
    letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
      (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    (affinePullbackCarrierIso admissible f c U V inside).moduleIso s
      (1 ⊗ₜ[Γ(T.base, U.1)] x) =
      ((B.moduleCarrier s).transition f).val.app (op V.1)
        (affinePullbackSectionsMap f.base ((B.moduleCarrier s).module T) U V inside x) := by
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
    (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  change ((B.moduleCarrier s).transition f).val.app (op V.1)
      (affinePullbackSectionsEquiv f.base ((B.moduleCarrier s).module T)
        ((admissible.1 s).1 T) U V inside (1 ⊗ₜ[Γ(T.base, U.1)] x)) = _
  exact congrArg (((B.moduleCarrier s).transition f).val.app (op V.1))
    (affinePullbackSectionsEquiv_unit f.base ((B.moduleCarrier s).module T)
      ((admissible.1 s).1 T) U V inside x)

end SHIGURE.StackQuantities.ResidualPullbackCarriers
