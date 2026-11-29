import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualInputPullback

/-! # Original primitive terms under structural affine pullback -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPrimitivePullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualComparisons ResidualTransport ResidualPullbackCarriers ResidualInputPullback
universe u

/-- A native pullback square gives its actual affine section square. -/
private theorem affinePullbackMap_square {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : X.Modules} {M' N' : Y.Modules} (a : M ⟶ N) (b : M' ⟶ N')
    (m : (Scheme.Modules.pullback f).obj M ⟶ M')
    (n : (Scheme.Modules.pullback f).obj N ⟶ N')
    (square : (Scheme.Modules.pullback f).map a ≫ n = m ≫ b)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : M.val.obj (op U.1)) :
    n.val.app (op V.1) (affinePullbackSectionsMap f N U V inside (a.val.app (op U.1) x)) =
      b.val.app (op V.1) (m.val.app (op V.1) (affinePullbackSectionsMap f M U V inside x)) := by
  have natural := affinePullbackSectionsMap_naturality f a U V inside x
  have evaluated := congrArg (fun z : (Scheme.Modules.pullback f).obj M ⟶ N' =>
    z.val.app (op V.1) (affinePullbackSectionsMap f M U V inside x)) square
  exact (congrArg (n.val.app (op V.1)) natural.symm).trans evaluated

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k}

/-- Every original written linear expression commutes with the actual
structural affine pullback. All expression constructors use the original
sheaf-level naturality proved before residual geometry. -/
theorem affineInputPullback_natural (admissible : B.HasAdmissibleCarriers)
    (preserves : B.PreservesOperations) (compatible : B.BaseCompatible)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1)
    {p q : LinearInputType B.ModuleSort B.SetSort}
    (e : LinearExpression (k := k) B.ModuleSort B.SetSort B.linearSignature p q) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T' V
    ∀ x : p.interpret (B.affineCarriers T c U),
      affineInputPullback admissible f c U V inside q
        (e.eval (B.affineOperations admissible T c U) x) =
      e.eval (B.affineOperations admissible T' (pullbackCommonChart admissible f c) V)
        (affineInputPullback admissible f c U V inside p x) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T' V
  intro x
  let c' := pullbackCommonChart admissible f c
  apply (B.affineTypeEquiv admissible T' c' V q).injective
  rewrite [affineInputPullback_affineTypeEquiv]
  have source : (B.sheafLinearExpression T c.carriers_locallySplit e).val.app (op U.1)
      (B.affineTypeEquiv admissible T c U p x) =
    B.affineTypeEquiv admissible T c U q (e.eval (B.affineOperations admissible T c U) x) :=
    LinearMap.congr_fun (B.sheafLinearExpression_affine admissible T c U e) x
  have target : (B.sheafLinearExpression T' c'.carriers_locallySplit e).val.app (op V.1)
      (B.affineTypeEquiv admissible T' c' V p (affineInputPullback admissible f c U V inside p x)) =
    B.affineTypeEquiv admissible T' c' V q
      (e.eval (B.affineOperations admissible T' c' V)
        (affineInputPullback admissible f c U V inside p x)) :=
    LinearMap.congr_fun (B.sheafLinearExpression_affine admissible T' c' V e)
      (affineInputPullback admissible f c U V inside p x)
  rewrite [← source, ← target, affineInputPullback_affineTypeEquiv]
  exact affinePullbackMap_square f.base
    (B.sheafLinearExpression T c.carriers_locallySplit e)
    (B.sheafLinearExpression T' c'.carriers_locallySplit e)
    (B.typeTransition admissible f c.carriers_locallySplit c'.carriers_locallySplit p)
    (B.typeTransition admissible f c.carriers_locallySplit c'.carriers_locallySplit q)
    (B.sheafLinearExpression_natural admissible preserves compatible f
      c.carriers_locallySplit c'.carriers_locallySplit e) U V inside
    (B.affineTypeEquiv admissible T c U p x)

/-- Original primitive operations are preserved by the constructed affine
scalar-extension comparison. The input equality is extended by the existing
universal property of scalar extension. -/
theorem affinePullbackCarrierIso_preserves (admissible : B.HasAdmissibleCarriers)
    (preserves : B.PreservesOperations) (compatible : B.BaseCompatible)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
      (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    (affinePullbackCarrierIso admissible f c U V inside).Preserves
      ((B.affineOperations admissible T c U).baseChange Γ(T'.base, V.1))
      (B.affineOperations admissible T' (pullbackCommonChart admissible f c) V) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T' V
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
    (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  intro o
  apply (B.linearSignature.source o).extensionUnit_ext (B.affineCarriers T c U) Γ(T'.base, V.1)
  intro x
  change (affinePullbackCarrierIso admissible f c U V inside).onType (B.linearSignature.target o)
      (((B.affineOperations admissible T c U).baseChange Γ(T'.base, V.1)).map o
        ((B.linearSignature.source o).extensionUnit (B.affineCarriers T c U) Γ(T'.base, V.1) x)) =
    (B.affineOperations admissible T' (pullbackCommonChart admissible f c) V).map o
      ((affinePullbackCarrierIso admissible f c U V inside).onType (B.linearSignature.source o)
        ((B.linearSignature.source o).extensionUnit (B.affineCarriers T c U) Γ(T'.base, V.1) x))
  rewrite [PrimitiveLinearInterpretation.baseChange_map_extensionUnit]
  change carrierInputUnit (B.affineCarriers T c U)
      (B.affineCarriers T' (pullbackCommonChart admissible f c) V)
      (affinePullbackCarrierIso admissible f c U V inside) (B.linearSignature.target o)
      ((B.affineOperations admissible T c U).map o x) =
    (B.affineOperations admissible T' (pullbackCommonChart admissible f c) V).map o
      (carrierInputUnit (B.affineCarriers T c U)
        (B.affineCarriers T' (pullbackCommonChart admissible f c) V)
        (affinePullbackCarrierIso admissible f c U V inside) (B.linearSignature.source o) x)
  rewrite [affinePullbackCarrierIso_inputUnit, affinePullbackCarrierIso_inputUnit]
  exact affineInputPullback_natural admissible preserves compatible f c U V inside (.primitive o) x

end SHIGURE.StackQuantities.ResidualPrimitivePullback
