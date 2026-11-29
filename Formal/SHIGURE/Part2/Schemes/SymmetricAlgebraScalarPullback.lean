import Formal.SHIGURE.Part2.Schemes.SymmetricAlgebraScalarHom
import Formal.SHIGURE.Part2.StackQuantities.SymmetricAlgebraModuleComparisons

/-! # Scalar symmetric extensions commute with actual pullback

The original native scalar square determines the square of actual
symmetric algebra maps. The structure-algebra comparison is the canonical
isomorphism between the two initial algebras. Passing to native modules
retains the original unit-module pullback comparison.
-/

noncomputable section
namespace SHIGURE.SchemeDescent.SymmetricAlgebraSheaf
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u

/-- Pullback of the identity structure algebra is canonically the identity algebra on the source scheme. -/
def unitAlgebraPullbackIso {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (pullbackAlgebra f).obj (Under.mk (𝟙 X.sheaf)) ≅ Under.mk (𝟙 Y.sheaf) := by
  letI : (pullbackAlgebra f).IsLeftAdjoint := (pullbackAlgebraAdjunction f).isLeftAdjoint
  exact ((Under.mkIdInitial (X := X.sheaf)).isInitialObj (pullbackAlgebra f)).uniqueUpToIso
    Under.mkIdInitial

/-- The canonical structure-algebra comparison has the original scheme map on functions as its adjoint. -/
theorem unitAlgebraPullbackIso_homEquiv {X Y : Scheme.{u}} (f : Y ⟶ X) :
    pullbackAlgebraHomEquiv f (Under.mk (𝟙 X.sheaf)) (unitAlgebraPullbackIso f).hom =
      QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage f :=
  Under.mkIdInitial.hom_ext _ _

/-- An ordinary adjunction transports a scalar compatibility square to its direct-image form. -/
private theorem scalar_square_adjoint {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {M V : C} {N W : D}
    (τ : L.obj M ⟶ N) (qM : M ⟶ V) (qN : N ⟶ W) (v : L.obj V ⟶ W)
    (square : τ ≫ qN = L.map qM ≫ v) :
    adj.homEquiv M N τ ≫ R.map qN = qM ≫ adj.homEquiv V W v := by
  rw [← adj.homEquiv_naturality_right, square, adj.homEquiv_naturality_left]

/-- The original scalar square evaluates the direct-image symmetric extension on every original generator. -/
private theorem direct_image_scalar_square {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (N : Y.Modules) (g : M ⟶ (Scheme.Modules.pushforward f).obj N)
    (qM : M ⟶ unitModule X) (qN : N ⟶ unitModule Y)
    (square : g ≫ (Scheme.Modules.pushforward f).map qN =
      qM ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) :
    directImageMap f g ≫ (pushforwardAlgebra f).map (scalarLift N qN) ≫
        (pushforwardAlgebraUnitIso f).hom =
      scalarLift M qM ≫ QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage f := by
  apply hom_ext
  intro U m
  change (scalarLift N qN).right.val.app (op (f ⁻¹ᵁ U.unop))
      ((directImageMap f g).right.val.app U ((ι M).val.app U m)) =
    (QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage f).right.val.app U
      ((scalarLift M qM).right.val.app U ((ι M).val.app U m))
  rw [directImageMap_ι, scalarLift_ι_apply, scalarLift_ι_apply,
    QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage, Under.mkIdInitial_to_right]
  exact congrArg (fun h => h.val.app U m) square

/-- The original native scalar square makes the actual raw symmetric-algebra pullback square commute. -/
theorem scalarLift_pullbackMap {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (N : Y.Modules) (τ : (Scheme.Modules.pullback f).obj M ⟶ N)
    (qM : M ⟶ unitModule X) (qN : N ⟶ unitModule Y)
    (square : τ ≫ qN = (Scheme.Modules.pullback f).map qM ≫
      (RealizationFamilies.unitModulePullbackIso f).hom) :
    pullbackMap f τ ≫ scalarLift N qN =
      (pullbackAlgebra f).map (scalarLift M qM) ≫ (unitAlgebraPullbackIso f).hom := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have h := scalar_square_adjoint adj τ qM qN (RealizationFamilies.unitModulePullbackIso f).hom square
  rw [RealizationFamilies.unitModulePullbackIso_homEquiv] at h
  have hs := direct_image_scalar_square f M N (adj.homEquiv M N τ) qM qN h
  apply (pullbackAlgebraHomEquiv f (algebra M)).injective
  change (pullbackAlgebraAdjunction f).homEquiv _ _ (pullbackMap f τ ≫ scalarLift N qN) ≫
      (pushforwardAlgebraUnitIso f).hom =
    (pullbackAlgebraAdjunction f).homEquiv _ _
      ((pullbackAlgebra f).map (scalarLift M qM) ≫ (unitAlgebraPullbackIso f).hom) ≫
        (pushforwardAlgebraUnitIso f).hom
  rw [Adjunction.homEquiv_naturality_right, pullbackMap_homEquiv,
    Adjunction.homEquiv_naturality_left, Category.assoc]
  change directImageMap f (adj.homEquiv M N τ) ≫
      (pushforwardAlgebra f).map (scalarLift N qN) ≫ (pushforwardAlgebraUnitIso f).hom =
    scalarLift M qM ≫ pullbackAlgebraHomEquiv f (Under.mk (𝟙 X.sheaf))
      (unitAlgebraPullbackIso f).hom
  rw [unitAlgebraPullbackIso_homEquiv]
  exact hs

/-- An actual algebra scalar square is the corresponding native module square on all original sections. -/
private theorem underlying_direct_image_scalar_square {X Y : Scheme.{u}} (f : Y ⟶ X)
    {C : Under X.sheaf} {D : Under Y.sheaf} (a : C ⟶ (pushforwardAlgebra f).obj D)
    (b : C ⟶ Under.mk (𝟙 X.sheaf)) (c : D ⟶ Under.mk (𝟙 Y.sheaf))
    (square : a ≫ (pushforwardAlgebra f).map c ≫ (pushforwardAlgebraUnitIso f).hom =
      b ≫ QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage f) :
    algebraUnderlyingDirectImageMap f a ≫ (Scheme.Modules.pushforward f).map
        ((algebraUnderlyingFunctor Y).map c ≫ (unitAlgebraUnderlyingIso Y).hom) =
      ((algebraUnderlyingFunctor X).map b ≫ (unitAlgebraUnderlyingIso X).hom) ≫
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
  apply SheafOfModules.hom_ext
  ext U m
  have h := congrArg (fun e => e.right.val.app U m) square
  change c.right.val.app (op (f ⁻¹ᵁ U.unop)) (a.right.val.app U m) =
    (QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage f).right.val.app U
      (b.right.val.app U m) at h
  rw [QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage, Under.mkIdInitial_to_right] at h
  exact h

/-- The raw symmetric-algebra module comparison preserves the actual scalar evaluation and unit pullback. -/
theorem scalarLift_underlying_pullback {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (qc : IsQuasiCoherentModule M) (N : Y.Modules)
    (τ : (Scheme.Modules.pullback f).obj M ⟶ N) [IsIso τ]
    (qM : M ⟶ unitModule X) (qN : N ⟶ unitModule Y)
    (square : τ ≫ qN = (Scheme.Modules.pullback f).map qM ≫
      (RealizationFamilies.unitModulePullbackIso f).hom) :
    (SymmetricAlgebraAffinePullback.underlyingModuleIso f M qc (asIso τ)).hom ≫
        (algebraUnderlyingFunctor Y).map (scalarLift N qN) ≫ (unitAlgebraUnderlyingIso Y).hom =
      (Scheme.Modules.pullback f).map
        ((algebraUnderlyingFunctor X).map (scalarLift M qM) ≫ (unitAlgebraUnderlyingIso X).hom) ≫
          (RealizationFamilies.unitModulePullbackIso f).hom := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have h := scalar_square_adjoint adj τ qM qN (RealizationFamilies.unitModulePullbackIso f).hom square
  rw [RealizationFamilies.unitModulePullbackIso_homEquiv] at h
  have hs := direct_image_scalar_square f M N (adj.homEquiv M N τ) qM qN h
  have hn := underlying_direct_image_scalar_square f (directImageMap f (adj.homEquiv M N τ))
    (scalarLift M qM) (scalarLift N qN) hs
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right,
    SHIGURE.StackQuantities.SymmetricAlgebraModuleComparisons.nativeTransition_homEquiv,
    Adjunction.homEquiv_naturality_left, RealizationFamilies.unitModulePullbackIso_homEquiv]
  exact hn

/-- A native scalar square passes through the actual reconstruction square before any concrete algebra family is inserted. -/
private theorem scalar_square_transport {C D : Type*} [Category C] [Category D]
    (P : C ⥤ D) {M M' V : C} {N N' W : D}
    (φ : M ⟶ M') (ψ : N ⟶ N') (t : P.obj M ⟶ N) (t' : P.obj M' ⟶ N')
    (q : M' ⟶ V) (q' : N' ⟶ W) (v : P.obj V ⟶ W)
    (reconstruction : P.map φ ≫ t' = t ≫ ψ)
    (evaluation : t' ≫ q' = P.map q ≫ v) :
    t ≫ (ψ ≫ q') = P.map (φ ≫ q) ≫ v := by
  calc
    t ≫ (ψ ≫ q') = (t ≫ ψ) ≫ q' := (Category.assoc _ _ _).symm
    _ = (P.map φ ≫ t') ≫ q' := congrArg (· ≫ q') reconstruction.symm
    _ = P.map φ ≫ (P.map q ≫ v) := by rw [Category.assoc, evaluation]
    _ = P.map (φ ≫ q) ≫ v := by rw [P.map_comp, Category.assoc]

/-- Scalar evaluation of the actual reconstructed symmetric-algebra family respects every original module transition. -/
theorem scalarLift_family_pullback {F : SHIGURE.StackGeometry.SchemePF.{u}}
    (Q : SHIGURE.StackQuantities.ModuleOnStackData F)
    (hQC : Q.IsQuasiCoherent) (hCart : Q.IsCartesian) (hCoh : Q.IsCoherent)
    {T T' : CategoryTheory.Pseudofunctor.CoGrothendieck F} (f : T' ⟶ T)
    (qT : Q.module T ⟶ unitModule T.base) (qT' : Q.module T' ⟶ unitModule T'.base)
    (square : Q.transition f ≫ qT' = (Scheme.Modules.pullback f.base).map qT ≫
      (RealizationFamilies.unitModulePullbackIso f.base).hom) :
    (SHIGURE.StackQuantities.algebraModuleOnStack (Q.symmetricAlgebra hQC hCart hCoh)).transition f ≫
        (algebraUnderlyingFunctor T'.base).map
          ((Q.symmetricAlgebra_sheafIso hQC hCart hCoh T').hom ≫ scalarLift (Q.module T') qT') ≫
            (unitAlgebraUnderlyingIso T'.base).hom =
      (Scheme.Modules.pullback f.base).map
        ((algebraUnderlyingFunctor T.base).map
          ((Q.symmetricAlgebra_sheafIso hQC hCart hCoh T).hom ≫ scalarLift (Q.module T) qT) ≫
            (unitAlgebraUnderlyingIso T.base).hom) ≫
              (RealizationFamilies.unitModulePullbackIso f.base).hom := by
  letI := hCart f
  have he := scalarLift_underlying_pullback f.base (Q.module T) (hQC T) (Q.module T')
    (Q.transition f) qT qT' square
  have hr := Q.symmetricAlgebra_module_transition hQC hCart hCoh f
  rewrite [(algebraUnderlyingFunctor T'.base).map_comp, (algebraUnderlyingFunctor T.base).map_comp]
  simp only [Category.assoc]
  exact scalar_square_transport (Scheme.Modules.pullback f.base) _ _ _ _ _ _ _ hr he

end SHIGURE.SchemeDescent.SymmetricAlgebraSheaf
