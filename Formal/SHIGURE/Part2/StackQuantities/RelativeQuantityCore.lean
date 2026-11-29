import Formal.SHIGURE.Part2.StackQuantities.QuantityLaws
import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleFunctoriality
import Formal.SHIGURE.Part2.Quotient.StackGeometry
import Formal.SHIGURE.Part2.MinimalScheme.AffineComparison
import Formal.SHIGURE.Part2.Schemes.FppfEpimorphisms
import Formal.SHIGURE.Part2.Schemes.ModuleTensorCoherence
import Formal.SHIGURE.Part2.Schemes.AffineTensorSections
import Formal.SHIGURE.Part2.Families.SchemeTensorPullback
import Formal.SHIGURE.Part2.Families.SchemeSections

/-! # Primitive sheaves and actual quantity modules

The original primitive module and locally split set sheaves interpret every
written linear expression. Actual sums, tensors and cokernels construct the
quantity module and recover its written presentation on affine charts.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open scoped TensorProduct Pseudofunctor.StrongTrans

universe u a b

variable {k : Type u} [CommRing k]
  {F : StackGeometry.SchemePF.{u}}

/-- Interpretation of the original linear type on a scheme. The free set
type is the sheafified free `𝒪`-module on the fppf set sheaf, not the free
module on its global sections. Sums, tensors and quotients are sheaf operations. -/
def linearTypeSheaf {S J : Type u} {T : Scheme.{u}}
    (E : S → T.Modules) (D : J → FppfSetCarrier T)
    (hD : ∀ j, (D j).IsLocallySplit) (p : LinearInputType S J) : T.Modules :=
  match p with
  | .scalar => unitModule T
  | .module s => E s
  | .freeSet j => freeFppfSetModule (D j) (hD j)
  | .sum I q => ∐ (fun i : I => linearTypeSheaf E D hD (q i))
  | .tensor q r => tensorModule (linearTypeSheaf E D hD q) (linearTypeSheaf E D hD r)

/-- Every written linear input has a quasi-coherent sheaf interpretation
when its original module carriers are quasi-coherent and its set carriers
are locally split. Arbitrary small sums use the actual sheaf coproduct. -/
theorem linearTypeSheaf_quasiCoherent {S J : Type u} {T : Scheme.{u}}
    (E : S → T.Modules) (D : J → FppfSetCarrier T)
    (hD : ∀ j, (D j).IsLocallySplit) (hE : ∀ s, IsQuasiCoherentModule (E s))
    (p : LinearInputType S J) : IsQuasiCoherentModule (linearTypeSheaf E D hD p) := by
  induction p with
  | scalar => exact RealizationFamilies.unitModule_isQuasiCoherent T
  | module s => exact hE s
  | freeSet j => exact freeFppfSetModule_quasiCoherent (D j) (hD j)
  | sum I q ih => exact MinimalScheme.coproduct_quasiCoherent _ ih
  | tensor p q hp hq => exact tensorModule_isQuasiCoherent hp hq

/-- Taking global sections of a module sheaf on `Spec R` sends the zero
morphism to the zero linear map, providing the zero-preservation structure
needed to form its cokernel comparison. -/
private theorem moduleSpecΓ_preservesZero (R : CommRingCat.{u}) :
    (moduleSpecΓFunctor (R := R)).PreservesZeroMorphisms where
  map_zero := by intro M N; rfl

/-- On a spectrum the actual global-section functor preserves the
cokernel of a map between quasi-coherent sheaves. The tilde counits and
preservation by the left adjoint identify the original comparison itself. -/
private theorem affineSections_cokernelComparison_isIso {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (f : M ⟶ N)
    (qcM : IsQuasiCoherentModule M) (qcN : IsQuasiCoherentModule N) :
    letI := moduleSpecΓ_preservesZero R
    IsIso (cokernelComparison f (moduleSpecΓFunctor (R := R))) := by
  letI := moduleSpecΓ_preservesZero R
  let G := moduleSpecΓFunctor (R := R)
  letI : G.PreservesZeroMorphisms := moduleSpecΓ_preservesZero R
  let T := tilde.functor R
  haveI : IsIso M.fromTildeΓ :=
    isIso_fromTildeΓ_iff.mpr ((affineQuasiCoherent_iff_essImage R M).mp qcM)
  haveI : IsIso N.fromTildeΓ :=
    isIso_fromTildeΓ_iff.mpr ((affineQuasiCoherent_iff_essImage R N).mp qcN)
  have qcC : IsQuasiCoherentModule (cokernel f) :=
    IsQuasiCoherentModule.cokernel f qcM qcN
  haveI : IsIso (cokernel f).fromTildeΓ :=
    isIso_fromTildeΓ_iff.mpr ((affineQuasiCoherent_iff_essImage R _).mp qcC)
  have naturality : T.map (G.map f) ≫ N.fromTildeΓ = M.fromTildeΓ ≫ f :=
    Scheme.Modules.fromTildeΓNatTrans.naturality f
  let e : T.obj (cokernel (G.map f)) ≅ cokernel f :=
    PreservesCokernel.iso T (G.map f) ≪≫
      cokernel.mapIso (T.map (G.map f)) f (asIso M.fromTildeΓ) (asIso N.fromTildeΓ) naturality
  have comm : T.map (cokernelComparison f G) ≫ (cokernel f).fromTildeΓ = e.hom := by
    apply (cancel_epi (T.map (cokernel.π (G.map f)))).1
    rw [← T.map_comp_assoc, π_comp_cokernelComparison]
    change T.map (G.map (cokernel.π f)) ≫ (cokernel f).fromTildeΓ = _
    have np : T.map (G.map (cokernel.π f)) ≫ (cokernel f).fromTildeΓ =
        N.fromTildeΓ ≫ cokernel.π f := Scheme.Modules.fromTildeΓNatTrans.naturality (cokernel.π f)
    rw [np]
    simp only [e, Iso.trans_hom, cokernel.mapIso_hom,
      PreservesCokernel.π_iso_hom_assoc, cokernel.map, cokernel.π_desc, asIso_hom]
  have normalized : T.map (cokernelComparison f G) = e.hom ≫ inv (cokernel f).fromTildeΓ := by
    apply (cancel_mono (cokernel f).fromTildeΓ).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, comm]
  haveI : IsIso (T.map (cokernelComparison f G)) := by rw [normalized]; infer_instance
  exact isIso_of_reflects_iso (cokernelComparison f G) T

/-- Evaluation of module sheaves on an open sends a zero sheaf morphism
to the zero map of sections. This supplies the structure used by the
cokernel comparison for affine-open sections. -/
private theorem affineModuleEvaluation_preservesZero (X : Scheme.{u}) (U : X.Opens) :
    (SheafOfModules.evaluation X.ringCatSheaf (op U)).PreservesZeroMorphisms where
  map_zero := by intro M N; rfl

/-- Actual sections on an affine open preserve cokernels of maps between
quasi-coherent sheaves. Restriction and the original tilde counits transport
the spectrum calculation to the specified open. -/
private theorem affineOpenSections_cokernelComparison_isIso {X : Scheme.{u}}
    (U : X.affineOpens) {M N : X.Modules} (f : M ⟶ N)
    (qcM : IsQuasiCoherentModule M) (qcN : IsQuasiCoherentModule N) :
    letI := affineModuleEvaluation_preservesZero X U.1
    IsIso (cokernelComparison f (SheafOfModules.evaluation X.ringCatSheaf (op U.1))) := by
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  let G := moduleSpecΓFunctor (R := Γ(X, U.1))
  let E := SheafOfModules.evaluation X.ringCatSheaf (op U.1)
  letI : G.PreservesZeroMorphisms := moduleSpecΓ_preservesZero Γ(X, U.1)
  letI : E.PreservesZeroMorphisms := affineModuleEvaluation_preservesZero X U.1
  have qcFM : IsQuasiCoherentModule (F.obj M) :=
    (affineQuasiCoherent_iff_essImage _ _).mpr (qcM U)
  have qcFN : IsQuasiCoherentModule (F.obj N) :=
    (affineQuasiCoherent_iff_essImage _ _).mpr (qcN U)
  haveI : IsIso (cokernelComparison (F.map f) G) :=
    affineSections_cokernelComparison_isIso (F.map f) qcFM qcFN
  have comparison_comp : cokernelComparison f (F ⋙ G) =
      cokernelComparison (F.map f) G ≫ G.map (cokernelComparison f F) := by
    apply (cancel_epi (cokernel.π ((F ⋙ G).map f))).1
    rw [π_comp_cokernelComparison]
    change G.map (F.map (cokernel.π f)) =
      cokernel.π (G.map (F.map f)) ≫ cokernelComparison (F.map f) G ≫
        G.map (cokernelComparison f F)
    rw [π_comp_cokernelComparison_assoc, ← G.map_comp, π_comp_cokernelComparison]
  haveI : IsIso (cokernelComparison f (F ⋙ G)) := by rw [comparison_comp]; infer_instance
  letI : PreservesColimit (parallelPair f 0) (F ⋙ G) :=
    PreservesCokernel.of_iso_comparison (G := F ⋙ G) (f := f)
  let e : F ⋙ G ≅ E := NatIso.ofComponents
    (fun M => affineModuleSectionsIso U.property M)
    (fun g => affineModuleSectionsIso_naturality U.property g)
  letI : PreservesColimit (parallelPair f 0) E := preservesColimit_of_natIso _ e
  infer_instance

/-- The original sheaf-level primitive structures of Definition 6.9.
There are no descended quantity modules or residual ideals among these inputs. -/
structure PrimitiveStructureOnStack
    (F : Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{a,b}) (k : Type u) [CommRing k] where
  ModuleSort : Type u
  SetSort : Type u
  linearSignature : PrimitiveLinearSignature ModuleSort SetSort
  setSignature : PrimitiveSetSignature SetSort
  moduleCarrier : ModuleSort → ModuleOnStackData F
  setCarrier (T : CoGrothendieck F) : SetSort → FppfSetCarrier T.base
  setTransition {T T' : CoGrothendieck F} (f : T' ⟶ T) (j : SetSort) :
    (fppfTopology.overMapPullback (Type u) f.base).obj (setCarrier T j) ⟶ setCarrier T' j
  operation (T : CoGrothendieck F) (hD : ∀ j, (setCarrier T j).IsLocallySplit)
      (o : linearSignature.Symbol) :
    linearTypeSheaf (fun s => (moduleCarrier s).module T) (setCarrier T) hD (linearSignature.source o) ⟶
      linearTypeSheaf (fun s => (moduleCarrier s).module T) (setCarrier T) hD (linearSignature.target o)
  setOperation (T : CoGrothendieck F) (o : setSignature.Symbol) :
    Limits.piObj (fun i => setCarrier T (setSignature.input o i)) ⟶ setCarrier T (setSignature.output o)
  baseMap (T : CoGrothendieck F) : T.base ⟶ Spec (CommRingCat.of k)

/-- The original primitive carrier data satisfy quasi-coherence and local
splitting. Compatibility of operations is kept separately below. -/
def PrimitiveStructureOnStack.HasAdmissibleCarriers (B : PrimitiveStructureOnStack F k) : Prop :=
  (∀ s, (B.moduleCarrier s).IsQuasiCoherent ∧ (B.moduleCarrier s).IsCartesian ∧
    (B.moduleCarrier s).IsCoherent) ∧
  (∀ {T T' : CoGrothendieck F} (f : T' ⟶ T) j, IsIso (B.setTransition f j))

/-- Pullback of a type is built from the original primitive transitions. -/
def PrimitiveStructureOnStack.typeTransition (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit)
    (p : LinearInputType B.ModuleSort B.SetSort) :
    (Scheme.Modules.pullback f.base).obj
      (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) hD p) ⟶
      linearTypeSheaf (fun s => (B.moduleCarrier s).module T') (B.setCarrier T') hD' p := by
  classical
  match p with
  | .scalar => exact (RealizationFamilies.unitModulePullbackIso f.base).hom
  | .module s => exact (B.moduleCarrier s).transition f
  | .freeSet j =>
      haveI : IsIso (B.setTransition f j) := admissible.2 f j
      exact (freeFppfSetModulePullbackIso (B.setCarrier T j) (hD j) f.base).hom ≫
        (freeFppfSetModuleIso _ _ ((hD j).pullback f.base) (hD' j)
          (asIso (B.setTransition f j))).hom
  | .sum I q =>
      exact inv (sigmaComparison (Scheme.Modules.pullback f.base)
          (fun i => linearTypeSheaf (fun s => (B.moduleCarrier s).module T)
            (B.setCarrier T) hD (q i))) ≫
        Limits.Sigma.map (fun i => B.typeTransition admissible f hD hD' (q i))
  | .tensor q r =>
      exact pullbackTensorMap f.base _ _ ≫
        tensorModuleMap (B.typeTransition admissible f hD hD' q)
          (B.typeTransition admissible f hD hD' r)

/-- Tensoring two invertible module-sheaf maps gives an invertible map.
The tensor of their associated isomorphisms has exactly this forward map. -/
private theorem tensorMap_iso {X : Scheme.{u}} {M M' N N' : X.Modules}
    (a : M ⟶ M') (b : N ⟶ N') (ha : IsIso a) (hb : IsIso b) :
    IsIso (tensorModuleMap a b) := by
  letI := ha
  letI := hb
  let e := tensorModuleIso (asIso a) (asIso b)
  have hom : e.hom = tensorModuleMap a b := rfl
  exact hom ▸ inferInstanceAs (IsIso e.hom)

/-- Every original input comparison is invertible, including on nonflat
tests. This follows from the original module/set carrier comparisons and
the actual pullback comparisons for unit, free module, sums and tensors. -/
theorem PrimitiveStructureOnStack.typeTransition_isIso (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit)
    (p : LinearInputType B.ModuleSort B.SetSort) :
    IsIso (B.typeTransition admissible f hD hD' p) := by
  classical
  induction p with
  | scalar =>
      change IsIso (RealizationFamilies.unitModulePullbackIso f.base).hom
      infer_instance
  | module s => exact (admissible.1 s).2.1 f
  | freeSet j =>
      haveI : IsIso (B.setTransition f j) := admissible.2 f j
      change IsIso ((freeFppfSetModulePullbackIso (B.setCarrier T j) (hD j) f.base).hom ≫
        (freeFppfSetModuleIso _ _ ((hD j).pullback f.base) (hD' j)
          (asIso (B.setTransition f j))).hom)
      infer_instance
  | sum I q ih =>
      haveI : ∀ i, IsIso (B.typeTransition admissible f hD hD' (q i)) := ih
      change IsIso (inv (sigmaComparison (Scheme.Modules.pullback f.base)
        (fun i => linearTypeSheaf (fun s => (B.moduleCarrier s).module T)
          (B.setCarrier T) hD (q i))) ≫
        Limits.Sigma.map (fun i => B.typeTransition admissible f hD hD' (q i)))
      infer_instance
  | tensor p q hp hq =>
      let M := linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) hD p
      let N := linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) hD q
      let a := B.typeTransition admissible f hD hD' p
      let b := B.typeTransition admissible f hD hD' q
      haveI : IsIso a := hp
      haveI : IsIso b := hq
      haveI : IsIso (pullbackTensorMap f.base M N) :=
        pullbackTensorMap_isIso f.base
          (linearTypeSheaf_quasiCoherent _ _ hD (fun s => (admissible.1 s).1 T) p)
          (linearTypeSheaf_quasiCoherent _ _ hD (fun s => (admissible.1 s).1 T) q)
      haveI : IsIso (tensorModuleMap a b) := tensorMap_iso a b hp hq
      change IsIso (pullbackTensorMap f.base M N ≫ tensorModuleMap a b)
      infer_instance

/-- Transport of a finite tuple of primitive set inputs through the
original sheaf transition maps. -/
def PrimitiveStructureOnStack.setInputTransition (B : PrimitiveStructureOnStack F k)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) {n : ℕ} (j : Fin n → B.SetSort) :
    (fppfTopology.overMapPullback (Type u) f.base).obj
      (Limits.piObj (fun i => B.setCarrier T (j i))) ⟶
        Limits.piObj (fun i => B.setCarrier T' (j i)) :=
  Limits.Pi.lift (fun i =>
    (fppfTopology.overMapPullback (Type u) f.base).map
      (Limits.Pi.π (fun i => B.setCarrier T (j i)) i) ≫ B.setTransition f (j i))

/-- Original set operations and their actual pullback transitions satisfy
the primitive preservation squares of Definition 6.9. -/
def PrimitiveStructureOnStack.PreservesSetOperations (B : PrimitiveStructureOnStack F k) : Prop :=
  ∀ {T T' : CoGrothendieck F} (f : T' ⟶ T) o,
    (fppfTopology.overMapPullback (Type u) f.base).map (B.setOperation T o) ≫
      B.setTransition f (B.setSignature.output o) =
        B.setInputTransition f (B.setSignature.input o) ≫ B.setOperation T' o

/-- The original set-carrier transitions have the actual identity and
composition laws of slice-site pullback. -/
def PrimitiveStructureOnStack.SetTransitionsCoherent (B : PrimitiveStructureOnStack F k) : Prop :=
  (∀ T j, B.setTransition (𝟙 T) j =
    (fppfTopology.overMapPullbackId (Type u) T.base).hom.app (B.setCarrier T j)) ∧
  (∀ {T₀ T₁ T₂ : CoGrothendieck F} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) j,
    B.setTransition (f ≫ g) j =
      (fppfTopology.overMapPullbackComp (Type u) f.base g.base).inv.app (B.setCarrier T₂ j) ≫
        (fppfTopology.overMapPullback (Type u) f.base).map (B.setTransition g j) ≫ B.setTransition f j)

/-- The coefficient structure is respected by the original test arrows. -/
def PrimitiveStructureOnStack.BaseCompatible (B : PrimitiveStructureOnStack F k) : Prop :=
  ∀ {T T' : CoGrothendieck F} (f : T' ⟶ T), f.base ≫ B.baseMap T = B.baseMap T'

/-- Structure arrows preserve the originally declared primitive operations.
This square precedes any construction of quantity or Law geometry. -/
def PrimitiveStructureOnStack.PreservesOperations (B : PrimitiveStructureOnStack F k) : Prop :=
  ∀ admissible : B.HasAdmissibleCarriers, ∀ {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit) o,
    (Scheme.Modules.pullback f.base).map (B.operation T hD o) ≫
      B.typeTransition admissible f hD hD' (B.linearSignature.target o) =
        B.typeTransition admissible f hD hD' (B.linearSignature.source o) ≫ B.operation T' hD' o

variable {B : PrimitiveStructureOnStack F k}

/-- One common splitting chart for all set sorts and operations. The same
scheme and the same chosen splitting are used for every sort, including
infinitely many sorts. This is original structure data, not quantity data. -/
structure CommonSplittingChart (B : PrimitiveStructureOnStack F k) (T : CoGrothendieck F) where
  Label : B.SetSort → Type u
  split (j : B.SetSort) : (B.setCarrier T j).val ≅ splitSetPresheaf T.base (Label j)
  setMap (o : B.setSignature.Symbol) :
    (∀ i, Label (B.setSignature.input o i)) → Label (B.setSignature.output o)

/-- An original global splitting is in particular a locally split
carrier, using the identity fppf cover and the specified splitting itself. -/
theorem CommonSplittingChart.carriers_locallySplit {T : CoGrothendieck F}
    (c : CommonSplittingChart B T) (j : B.SetSort) : (B.setCarrier T j).IsLocallySplit :=
  (FppfSetSplitting.ofGlobalSplit (B.setCarrier T j) (c.split j)).isLocallySplit

/-- Map the labels of an actual locally constant split set sheaf. This
internal API keeps both its local sections and its restriction maps. -/
private def splitSetMap (T : Scheme.{u}) {A A' : Type u} (f : A → A') :
    splitSetPresheaf T A ⟶ splitSetPresheaf T A' where
  app _ s := LocallyConstant.map f s
  naturality := by
    intro U V h
    funext s
    apply LocallyConstant.ext
    intro x
    rfl

/-- A finite tuple of locally constant local inputs is locally constant;
the single finite intersection is what makes arbitrary arity families valid. -/
private def splitSetTuple {X : Type u} [TopologicalSpace X] {n : ℕ}
    {A : Fin n → Type u} (s : ∀ i, LocallyConstant X (A i)) : LocallyConstant X (∀ i, A i) :=
  ⟨fun x i => s i x, (IsLocallyConstant.iff_eventually_eq _).mpr (fun x => by
    filter_upwards [Filter.eventually_all.mpr (fun i => (s i).isLocallyConstant.eventually_eq x)] with y hy
    exact funext hy)⟩

/-- Read a declared set map through the common constant-sheaf splitting. -/
def CommonSplittingChart.operationSheaf {T : CoGrothendieck F}
    (c : CommonSplittingChart B T) (o : B.setSignature.Symbol) :
    Limits.piObj (fun i => B.setCarrier T (B.setSignature.input o i)) ⟶
      B.setCarrier T (B.setSignature.output o) := by
  let source := Limits.piObj (fun i => B.setCarrier T (B.setSignature.input o i))
  let toSplit : source.val ⟶ splitSetPresheaf T.base (c.Label (B.setSignature.output o)) := {
    app U s := LocallyConstant.map (c.setMap o) (splitSetTuple (fun i =>
      (c.split (B.setSignature.input o i)).hom.app U
        ((Limits.Pi.π (fun i => B.setCarrier T (B.setSignature.input o i)) i).val.app U s)))
    naturality := by
      intro U V f
      funext s
      apply LocallyConstant.ext
      intro x
      change c.setMap o (fun i => _) = c.setMap o (fun i => _)
      congr 1
      funext i
      have hp := congrFun ((Limits.Pi.π
        (fun i => B.setCarrier T (B.setSignature.input o i)) i).val.naturality f) s
      have hc := congrFun ((c.split (B.setSignature.input o i)).hom.naturality f)
        ((Limits.Pi.π (fun i => B.setCarrier T (B.setSignature.input o i)) i).val.app U s)
      exact congrArg (fun z : LocallyConstant V.unop.left (c.Label (B.setSignature.input o i)) => z x)
        ((congrArg ((c.split (B.setSignature.input o i)).hom.app V) hp).trans hc) }
  exact ⟨toSplit ≫ (c.split (B.setSignature.output o)).inv⟩

/-- The common chart respects all original set operations simultaneously. -/
def CommonSplittingChart.PreservesOperations {T : CoGrothendieck F}
    (c : CommonSplittingChart B T) : Prop :=
  ∀ o, c.operationSheaf o = B.setOperation T o

/-- The original primitive coefficients over an affine open are read from
the actual sheaves. This is a construction, not a supplied local module. -/
def PrimitiveStructureOnStack.affineCarriers (B : PrimitiveStructureOnStack F k)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T) (U : T.base.affineOpens) :
    AffineCarriers Γ(T.base, U.1) B.ModuleSort B.SetSort where
  moduleCarrier s := ((B.moduleCarrier s).module T).val.obj (op U.1)
  setCarrier := c.Label

/-- The original affine inputs map to their actual interpreted sheaf
sections. Free inputs use the chosen splitting of the original set sheaf;
sums retain each named summand and tensors use the original sheafification
unit. Invertibility under admissibility is proved separately. -/
def PrimitiveStructureOnStack.affineTypeMap (B : PrimitiveStructureOnStack F k)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    (p : LinearInputType B.ModuleSort B.SetSort) :
    p.interpret (B.affineCarriers T c U) →ₗ[Γ(T.base, U.1)]
      (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T)
        c.carriers_locallySplit p).val.obj (op U.1) := by
  classical
  match p with
  | .scalar => exact LinearMap.id
  | .module s => exact LinearMap.id
  | .freeSet j => exact (freeFppfSetModuleSplitAffineSections
      (B.setCarrier T j) (c.carriers_locallySplit j) (c.split j) U).inv.hom
  | .sum I q =>
      exact DFinsupp.lsum Γ(T.base, U.1) (fun i =>
        ((Sigma.ι (fun i => linearTypeSheaf (fun s => (B.moduleCarrier s).module T)
          (B.setCarrier T) c.carriers_locallySplit (q i)) i).val.app (op U.1)).hom.comp
            (B.affineTypeMap T c U (q i)))
  | .tensor q r =>
      exact (RealizationFamilies.sectionTensorMap
        (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) c.carriers_locallySplit q)
        (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) c.carriers_locallySplit r)
        U.1).comp (TensorProduct.map (B.affineTypeMap T c U q) (B.affineTypeMap T c U r))

/-- Actual affine sections of every interpreted input recover the
original written module. Sums use the original summands, free set types the
specified label splitting, and tensors the canonical sheafification map. -/
def PrimitiveStructureOnStack.affineTypeEquiv (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    (p : LinearInputType B.ModuleSort B.SetSort) :
    p.interpret (B.affineCarriers T c U) ≃ₗ[Γ(T.base, U.1)]
      (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T)
        c.carriers_locallySplit p).val.obj (op U.1) := by
  classical
  induction p with
  | scalar => exact LinearEquiv.refl _ _
  | module s => exact LinearEquiv.refl _ _
  | freeSet j => exact (freeFppfSetModuleSplitAffineSections
      (B.setCarrier T j) (c.carriers_locallySplit j) (c.split j) U).symm.toLinearEquiv
  | sum I q ih =>
      exact (DFinsupp.mapRange.linearEquiv ih).trans
        (MinimalScheme.coproductAffineSectionsEquiv U
          (fun i => linearTypeSheaf (fun s => (B.moduleCarrier s).module T)
            (B.setCarrier T) c.carriers_locallySplit (q i))
          (fun i => linearTypeSheaf_quasiCoherent _ _ _
            (fun s => (admissible.1 s).1 T) (q i))).symm
  | tensor p q hp hq =>
      exact (TensorProduct.congr hp hq).trans
        (affineSectionTensorEquiv _ _
          (linearTypeSheaf_quasiCoherent _ _ _ (fun s => (admissible.1 s).1 T) p)
          (linearTypeSheaf_quasiCoherent _ _ _ (fun s => (admissible.1 s).1 T) q) U)

/-- The affine equivalence has exactly the original generator map as
its forward linear map. In particular, no inverse was chosen independently
of the original label, summand or tensor-unit comparison. -/
theorem PrimitiveStructureOnStack.affineTypeEquiv_toLinearMap (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    (p : LinearInputType B.ModuleSort B.SetSort) :
    (B.affineTypeEquiv admissible T c U p).toLinearMap = B.affineTypeMap T c U p := by
  classical
  induction p with
  | scalar => rfl
  | module s => rfl
  | freeSet j => rfl
  | sum I q ih =>
      apply DFinsupp.lhom_ext
      intro i x
      let D := fun i => linearTypeSheaf (fun s => (B.moduleCarrier s).module T)
        (B.setCarrier T) c.carriers_locallySplit (q i)
      let qc : ∀ i, IsQuasiCoherentModule (D i) := fun i =>
        linearTypeSheaf_quasiCoherent (fun s => (B.moduleCarrier s).module T) (B.setCarrier T)
          c.carriers_locallySplit (fun s => (admissible.1 s).1 T) (q i)
      change (MinimalScheme.coproductAffineSectionsEquiv U D qc).symm
          ((DFinsupp.mapRange.linearEquiv (fun i => B.affineTypeEquiv admissible T c U (q i)))
            (DFinsupp.single i x)) =
        (DFinsupp.lsum (R := Γ(T.base, U.1)) Γ(T.base, U.1) (fun i =>
          ((Limits.Sigma.ι D i).val.app (op U.1)).hom.comp (B.affineTypeMap T c U (q i))))
            (DFinsupp.single i x)
      rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single, DFinsupp.lsum_single]
      change (MinimalScheme.coproductAffineSectionsEquiv U D qc).symm
        (DFinsupp.single i (B.affineTypeEquiv admissible T c U (q i) x)) =
          (Limits.Sigma.ι D i).val.app (op U.1) (B.affineTypeMap T c U (q i) x)
      rw [show B.affineTypeEquiv admissible T c U (q i) x = B.affineTypeMap T c U (q i) x from
        LinearMap.congr_fun (ih i) x]
      exact MinimalScheme.coproductAffineSectionsEquiv_symm_lof U D qc i _
  | tensor p q hp hq =>
      apply TensorProduct.ext'
      intro x y
      let M := linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) c.carriers_locallySplit p
      let N := linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) c.carriers_locallySplit q
      let eP := B.affineTypeEquiv admissible T c U p
      let eQ := B.affineTypeEquiv admissible T c U q
      let a := B.affineTypeMap T c U p
      let b := B.affineTypeMap T c U q
      change affineSectionTensorEquiv M N
          (linearTypeSheaf_quasiCoherent _ _ _ (fun s => (admissible.1 s).1 T) p)
          (linearTypeSheaf_quasiCoherent _ _ _ (fun s => (admissible.1 s).1 T) q) U
          ((TensorProduct.congr eP eQ) (x ⊗ₜ[Γ(T.base, U.1)] y)) =
        RealizationFamilies.sectionTensorMap M N U.1 ((TensorProduct.map a b) (x ⊗ₜ[Γ(T.base, U.1)] y))
      rw [TensorProduct.congr_tmul, TensorProduct.map_tmul]
      rw [show eP x = a x from LinearMap.congr_fun hp x,
        show eQ y = b y from LinearMap.congr_fun hq y]
      rfl

/-- The affine input equivalence sends `x ⊗ y` to the sheaf tensor of
the two corresponding sections on the same affine open. This fixes the
comparison on pure tensors through the section tensor map. -/
theorem PrimitiveStructureOnStack.affineTypeEquiv_tensor_pure (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    (p q : LinearInputType B.ModuleSort B.SetSort)
    (x : p.interpret (B.affineCarriers T c U)) (y : q.interpret (B.affineCarriers T c U)) :
    B.affineTypeEquiv admissible T c U (.tensor p q) (x ⊗ₜ[Γ(T.base, U.1)] y) =
      tensorModulePure
        (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) c.carriers_locallySplit p)
        (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) c.carriers_locallySplit q)
        (op U.1) (B.affineTypeEquiv admissible T c U p x) (B.affineTypeEquiv admissible T c U q y) := by
  change affineSectionTensorEquiv _ _
      (linearTypeSheaf_quasiCoherent _ _ c.carriers_locallySplit (fun s => (admissible.1 s).1 T) p)
      (linearTypeSheaf_quasiCoherent _ _ c.carriers_locallySplit (fun s => (admissible.1 s).1 T) q) U
      ((TensorProduct.congr (B.affineTypeEquiv admissible T c U p)
        (B.affineTypeEquiv admissible T c U q)) (x ⊗ₜ[Γ(T.base, U.1)] y)) = _
  rw [TensorProduct.congr_tmul, affineSectionTensorEquiv_pure]

/-- A written input supported only at index `i` becomes the section
obtained by applying the `i`th sheaf coproduct inclusion to its affine
interpretation. Thus the comparison preserves the named summand. -/
theorem PrimitiveStructureOnStack.affineTypeEquiv_sum_single (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    {I : Type u} [DecidableEq I] (p : I → LinearInputType B.ModuleSort B.SetSort) (i : I)
    (x : (p i).interpret (B.affineCarriers T c U)) :
    B.affineTypeEquiv admissible T c U (.sum I p) (DFinsupp.single i x) =
      (Limits.Sigma.ι (fun j => linearTypeSheaf (fun s => (B.moduleCarrier s).module T)
        (B.setCarrier T) c.carriers_locallySplit (p j)) i).val.app (op U.1)
          (B.affineTypeEquiv admissible T c U (p i) x) := by
  classical
  let D := fun j => linearTypeSheaf (fun s => (B.moduleCarrier s).module T)
    (B.setCarrier T) c.carriers_locallySplit (p j)
  change (B.affineTypeEquiv admissible T c U (.sum I p)).toLinearMap (DFinsupp.single i x) = _
  rw [B.affineTypeEquiv_toLinearMap admissible T c U (.sum I p)]
  change (DFinsupp.lsum (R := Γ(T.base, U.1)) Γ(T.base, U.1) (fun j =>
    ((Limits.Sigma.ι D j).val.app (op U.1)).hom.comp (B.affineTypeMap T c U (p j))))
      (DFinsupp.single i x) = _
  rw [DFinsupp.lsum_single]
  exact congrArg ((Limits.Sigma.ι D i).val.app (op U.1)).hom
    (LinearMap.congr_fun (B.affineTypeEquiv_toLinearMap admissible T c U (p i)) x).symm

/-- The original primitive maps on an affine splitting chart. -/
def PrimitiveStructureOnStack.affineOperations (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (T : CoGrothendieck F) (c : CommonSplittingChart B T) (U : T.base.affineOpens) :
    PrimitiveLinearInterpretation (B.affineCarriers T c U) B.linearSignature where
  map o := (B.affineTypeEquiv admissible T c U (B.linearSignature.target o)).symm.toLinearMap.comp
    (((B.operation T c.carriers_locallySplit o).val.app (op U.1)).hom.comp
      (B.affineTypeEquiv admissible T c U (B.linearSignature.source o)).toLinearMap)

/-- The set maps on an affine splitting chart are the declared maps of
its common label sets, not maps on a substituted global-section carrier. -/
def PrimitiveStructureOnStack.affineSetOperations (B : PrimitiveStructureOnStack F k)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T) (U : T.base.affineOpens) :
    PrimitiveSetInterpretation (B.affineCarriers T c U) B.setSignature where
  map := c.setMap

/-- The coefficient action on an affine open comes from the original
structural morphism to `Spec k`. -/
def PrimitiveStructureOnStack.affineAlgebra (B : PrimitiveStructureOnStack F k)
    (T : CoGrothendieck F) (U : T.base.affineOpens) : Algebra k Γ(T.base, U.1) :=
  ((T.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom.comp
    ((B.baseMap T).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra

/-- Multiply a module-sheaf map by a global scalar section, restricting
that same scalar along every open. This is the actual sheaf operation used
for the scalar constructor of the original written linear syntax. -/
private def scaleModuleSheafMap {X : Scheme.{u}} {M N : X.Modules}
    (r : Γ(X, ⊤)) (f : M ⟶ N) : M ⟶ N where
  val := {
    app U := by
      letI : CommRing (X.ringCatSheaf.val.obj U) := (X.presheaf.obj U).commRing
      let rU : X.ringCatSheaf.val.obj U :=
        (X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op).hom r
      exact ModuleCat.ofHom (rU • (f.val.app U).hom)
    naturality := by
      intro U V i
      ext m
      change (show X.ringCatSheaf.val.obj V from
          (X.presheaf.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op).hom r) •
          (f.val.app V).hom (M.val.map i m) =
        N.val.map i ((show X.ringCatSheaf.val.obj U from
          (X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op).hom r) •
          (f.val.app U).hom m)
      rw [N.val.map_smul, ← PresheafOfModules.naturality_apply]
      congr 1
      change (X.presheaf.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op).hom r =
        (X.presheaf.map i).hom ((X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op).hom r)
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      congr 2 }

/-- Postcomposing a scalar-multiplied sheaf map gives the same map as
multiplying the composite by that scalar. On every open this is linearity
of the postcomposed map over the restricted scalar. -/
private theorem scaleModuleSheafMap_comp_right {X : Scheme.{u}} {M N P : X.Modules}
    (r : Γ(X, ⊤)) (f : M ⟶ N) (g : N ⟶ P) :
    scaleModuleSheafMap r f ≫ g = scaleModuleSheafMap r (f ≫ g) := by
  ext U m
  exact (g.val.app (op U)).hom.map_smul _ _

/-- Precomposing a scalar-multiplied sheaf map places the same scalar
on the composite; both sides evaluate to the restricted scalar times the
image under the two successive maps. -/
private theorem scaleModuleSheafMap_comp_left {X : Scheme.{u}} {M N P : X.Modules}
    (r : Γ(X, ⊤)) (f : M ⟶ N) (g : N ⟶ P) :
    f ≫ scaleModuleSheafMap r g = scaleModuleSheafMap r (f ≫ g) := by
  rfl

/-- Direct image restricts the original global scalar through the actual
structure-sheaf map, on every open of the target scheme. -/
private theorem pushforward_scaleModuleSheafMap {X Y : Scheme.{u}} (f : Y ⟶ X)
    (r : Γ(X, ⊤)) {M N : Y.Modules} (g : M ⟶ N) :
    (Scheme.Modules.pushforward f).map (scaleModuleSheafMap (f.appTop.hom r) g) =
      scaleModuleSheafMap r ((Scheme.Modules.pushforward f).map g) := by
  ext U m
  change (show Y.ringCatSheaf.val.obj (op (f ⁻¹ᵁ U)) from
      (Y.presheaf.map (homOfLE (show f ⁻¹ᵁ U ≤ ⊤ from le_top)).op).hom (f.appTop.hom r)) •
      (g.val.app (op (f ⁻¹ᵁ U))).hom m =
    (show Y.ringCatSheaf.val.obj (op (f ⁻¹ᵁ U)) from
      (f.app U).hom ((X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom r)) •
      (g.val.app (op (f ⁻¹ᵁ U))).hom m
  congr 1
  exact congrArg (fun a : Γ(X, ⊤) ⟶ Γ(Y, f ⁻¹ᵁ U) => a.hom r)
    (f.naturality (homOfLE (show U ≤ ⊤ from le_top)).op).symm

/-- Actual module pullback preserves multiplication by the original
pulled-back global scalar. This is proved by the module adjunction and
the original direct-image scalar equation, without a flatness hypothesis. -/
private theorem pullback_scaleModuleSheafMap {X Y : Scheme.{u}} (f : Y ⟶ X)
    (r : Γ(X, ⊤)) {M N : X.Modules} (g : M ⟶ N) :
    (Scheme.Modules.pullback f).map (scaleModuleSheafMap r g) =
      scaleModuleSheafMap (f.appTop.hom r) ((Scheme.Modules.pullback f).map g) := by
  let F := Scheme.Modules.pullback f
  let G := Scheme.Modules.pushforward f
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  calc
    adj.unit.app M ≫ G.map (F.map (scaleModuleSheafMap r g)) =
        scaleModuleSheafMap r g ≫ adj.unit.app N := (adj.unit.naturality _).symm
    _ = scaleModuleSheafMap r (g ≫ adj.unit.app N) := scaleModuleSheafMap_comp_right _ _ _
    _ = scaleModuleSheafMap r (adj.unit.app M ≫ G.map (F.map g)) :=
      congrArg (scaleModuleSheafMap r) (adj.unit.naturality g)
    _ = adj.unit.app M ≫ scaleModuleSheafMap r (G.map (F.map g)) :=
      (scaleModuleSheafMap_comp_left _ _ _).symm
    _ = adj.unit.app M ≫ G.map (scaleModuleSheafMap (f.appTop.hom r) (F.map g)) := by
      rw [pushforward_scaleModuleSheafMap]

/-- A coefficient in `k`, read as a global section through the original
base morphism, pulls back to its section on the new test. The equality
follows from compatibility of the two morphisms to `Spec k`. -/
private theorem originalScalarSection_natural (B : PrimitiveStructureOnStack F k)
    (compatible : B.BaseCompatible) {T T' : CoGrothendieck F} (f : T' ⟶ T) (a : k) :
    f.base.appTop.hom
        (((B.baseMap T).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom) a) =
      ((B.baseMap T').appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom) a :=
  congrArg (fun g : T'.base ⟶ Spec (CommRingCat.of k) =>
    g.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a)) (compatible f)

/-- Pulling forward a coproduct inclusion and then applying the
coproduct transition is the corresponding component transition followed
by the new inclusion. The inverse coproduct comparison has direction
from the functor applied to the coproduct to the coproduct of its images. -/
private theorem sumTransition_include {C D : Type*} [Category C] [Category D]
    {I : Type u} [HasCoproductsOfShape I C] [HasCoproductsOfShape I D]
    (F : C ⥤ D) [PreservesColimitsOfShape (Discrete I) F]
    (A : I → C) (A' : I → D) (a : ∀ i, F.obj (A i) ⟶ A' i) (i : I) :
    F.map (Limits.Sigma.ι A i) ≫ inv (sigmaComparison F A) ≫ Limits.Sigma.map a =
      a i ≫ Limits.Sigma.ι A' i := by
  rw [map_ι_comp_inv_sigmaComparison_assoc, Limits.Sigma.ι_map]

/-- Componentwise commuting squares induce a commuting square for maps
out of a coproduct. The induced transition first inverts the preservation
comparison and then takes the coproduct of the component transitions;
equality is checked on each coproduct inclusion. -/
private theorem sumTransition_desc {C D : Type*} [Category C] [Category D]
    {I : Type u} [HasCoproductsOfShape I C] [HasCoproductsOfShape I D]
    (F : C ⥤ D) [PreservesColimitsOfShape (Discrete I) F]
    (A : I → C) (A' : I → D) (a : ∀ i, F.obj (A i) ⟶ A' i)
    {N : C} {N' : D} (v : F.obj N ⟶ N') (g : ∀ i, A i ⟶ N) (g' : ∀ i, A' i ⟶ N')
    (h : ∀ i, F.map (g i) ≫ v = a i ≫ g' i) :
    F.map (Limits.Sigma.desc g) ≫ v =
      inv (sigmaComparison F A) ≫ Limits.Sigma.map a ≫ Limits.Sigma.desc g' := by
  apply (cancel_epi (sigmaComparison F A)).1
  simp only [IsIso.hom_inv_id_assoc]
  apply Limits.Sigma.hom_ext
  intro i
  rw [ι_comp_sigmaComparison_assoc, ← F.map_comp_assoc, Limits.Sigma.ι_desc,
    Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc]
  exact h i

/-- The tensor transition commutes with swapping the two factors:
pulling back the original symmetry and transporting the reversed factors
equals transporting first and applying the target symmetry. -/
private theorem tensorTransition_comm {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M N : X.Modules) (M' N' : Y.Modules)
    (a : (Scheme.Modules.pullback f).obj M ⟶ M')
    (b : (Scheme.Modules.pullback f).obj N ⟶ N') :
    (Scheme.Modules.pullback f).map (tensorModuleComm M N).hom ≫
        pullbackTensorMap f N M ≫ tensorModuleMap b a =
      pullbackTensorMap f M N ≫ tensorModuleMap a b ≫ (tensorModuleComm M' N').hom := by
  rw [← Category.assoc, ← pullbackTensorMap_comm, Category.assoc,
    ← tensorModuleComm_naturality]

/-- Two commuting squares for module maps produce the commuting square
for their tensor. The pullback tensor comparison is followed by the
tensor of the source or target transitions on the respective sides. -/
private theorem tensorTransition_tensor {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M M₁ N N₁ : X.Modules) (M' M₁' N' N₁' : Y.Modules)
    (g : M ⟶ M₁) (h : N ⟶ N₁) (g' : M' ⟶ M₁') (h' : N' ⟶ N₁')
    (a : (Scheme.Modules.pullback f).obj M ⟶ M')
    (a₁ : (Scheme.Modules.pullback f).obj M₁ ⟶ M₁')
    (b : (Scheme.Modules.pullback f).obj N ⟶ N')
    (b₁ : (Scheme.Modules.pullback f).obj N₁ ⟶ N₁')
    (hg : (Scheme.Modules.pullback f).map g ≫ a₁ = a ≫ g')
    (hh : (Scheme.Modules.pullback f).map h ≫ b₁ = b ≫ h') :
    (Scheme.Modules.pullback f).map (tensorModuleMap g h) ≫
        pullbackTensorMap f M₁ N₁ ≫ tensorModuleMap a₁ b₁ =
      pullbackTensorMap f M N ≫ tensorModuleMap a b ≫ tensorModuleMap g' h' := by
  rw [← Category.assoc, pullbackTensorMap_naturality, Category.assoc,
    ← tensorModuleMap_comp, hg, hh, tensorModuleMap_comp]

/-- The transition on a threefold tensor commutes with reassociation
from `(M ⊗ N) ⊗ P` to `M ⊗ (N ⊗ P)`. Factoring the nested transitions
reduces the calculation to pullback associativity and naturality of the
module-sheaf associator. -/
private theorem tensorTransition_assoc {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M N P : X.Modules) (M' N' P' : Y.Modules)
    (a : (Scheme.Modules.pullback f).obj M ⟶ M')
    (b : (Scheme.Modules.pullback f).obj N ⟶ N')
    (c : (Scheme.Modules.pullback f).obj P ⟶ P') :
    (Scheme.Modules.pullback f).map (tensorModuleAssoc M N P).hom ≫
        pullbackTensorMap f M (tensorModule N P) ≫
          tensorModuleMap a (pullbackTensorMap f N P ≫ tensorModuleMap b c) =
      pullbackTensorMap f (tensorModule M N) P ≫
        tensorModuleMap (pullbackTensorMap f M N ≫ tensorModuleMap a b) c ≫
          (tensorModuleAssoc M' N' P').hom := by
  let F := Scheme.Modules.pullback f
  have leftFactor : tensorModuleMap (pullbackTensorMap f M N ≫ tensorModuleMap a b) c =
      tensorModuleMap (pullbackTensorMap f M N) (𝟙 (F.obj P)) ≫
        tensorModuleMap (tensorModuleMap a b) c := by
    simpa only [Category.id_comp] using tensorModuleMap_comp
      (pullbackTensorMap f M N) (tensorModuleMap a b) (𝟙 (F.obj P)) c
  have rightFactor : tensorModuleMap a (pullbackTensorMap f N P ≫ tensorModuleMap b c) =
      tensorModuleMap (𝟙 (F.obj M)) (pullbackTensorMap f N P) ≫
        tensorModuleMap a (tensorModuleMap b c) := by
    simpa only [Category.id_comp] using tensorModuleMap_comp
      (𝟙 (F.obj M)) a (pullbackTensorMap f N P) (tensorModuleMap b c)
  symm
  calc
    _ = pullbackTensorMap f (tensorModule M N) P ≫
        tensorModuleMap (pullbackTensorMap f M N) (𝟙 (F.obj P)) ≫
          tensorModuleMap (tensorModuleMap a b) c ≫ (tensorModuleAssoc M' N' P').hom := by
      rw [leftFactor]
      simp only [Category.assoc]
    _ = pullbackTensorMap f (tensorModule M N) P ≫
        tensorModuleMap (pullbackTensorMap f M N) (𝟙 (F.obj P)) ≫
          (tensorModuleAssoc (F.obj M) (F.obj N) (F.obj P)).hom ≫
            tensorModuleMap a (tensorModuleMap b c) := by
      rw [tensorModuleAssoc_naturality]
    _ = (pullbackTensorMap f (tensorModule M N) P ≫
        tensorModuleMap (pullbackTensorMap f M N) (𝟙 (F.obj P)) ≫
          (tensorModuleAssoc (F.obj M) (F.obj N) (F.obj P)).hom) ≫
            tensorModuleMap a (tensorModuleMap b c) := by simp only [Category.assoc]
    _ = (F.map (tensorModuleAssoc M N P).hom ≫ pullbackTensorMap f M (tensorModule N P) ≫
        tensorModuleMap (𝟙 (F.obj M)) (pullbackTensorMap f N P)) ≫
          tensorModuleMap a (tensorModuleMap b c) := by rw [pullbackTensorMap_assoc]
    _ = F.map (tensorModuleAssoc M N P).hom ≫ pullbackTensorMap f M (tensorModule N P) ≫
        tensorModuleMap a (pullbackTensorMap f N P ≫ tensorModuleMap b c) := by
      rw [rightFactor]
      simp only [Category.assoc]

/-- A square commuting with the forward arrows of two isomorphisms also
commutes with their inverse arrows. Cancelling the functor image of the
first forward arrow gives the required inverse-direction equality. -/
private theorem mapIso_inv_square {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {M N : C} {M' N' : D} (i : M ≅ N) (j : M' ≅ N')
    (a : F.obj M ⟶ M') (b : F.obj N ⟶ N')
    (h : F.map i.hom ≫ b = a ≫ j.hom) : F.map i.inv ≫ a = b ≫ j.inv := by
  apply (cancel_epi (F.map i.hom)).1
  rw [← F.map_comp_assoc, i.hom_inv_id, F.map_id, Category.id_comp,
    ← Category.assoc, h, Category.assoc, j.hom_inv_id, Category.comp_id]

/-- A coproduct transition assembled from the components of a natural
isomorphism `G ≅ 𝟭 C` is its component on the coproduct itself. The
coproduct comparison and naturality reduce this to each inclusion. -/
theorem coproductTransition_id {C : Type*} [Category C]
    {I : Type u} [HasCoproductsOfShape I C] (G : C ⥤ C)
    [PreservesColimitsOfShape (Discrete I) G] (e : G ≅ 𝟭 C) (A : I → C) :
    inv (sigmaComparison G A) ≫ Limits.Sigma.map (fun i => e.hom.app (A i)) =
      e.hom.app (∐ A) := by
  apply (cancel_epi (sigmaComparison G A)).1
  simp only [IsIso.hom_inv_id_assoc]
  apply Limits.Sigma.hom_ext
  intro i
  rw [Limits.Sigma.ι_map, ι_comp_sigmaComparison_assoc]
  exact (e.hom.naturality (Limits.Sigma.ι A i)).symm

/-- Composition laws for all component transitions imply the same law
for the coproduct transition. The direct `K` transition first uses the
inverse constraint `G ⋙ H ≅ K`, then the image under `H` of the `G`
transition, and finally the `H` transition. -/
theorem coproductTransition_comp {C D E : Type*} [Category C] [Category D] [Category E]
    {I : Type u} [HasCoproductsOfShape I C] [HasCoproductsOfShape I D] [HasCoproductsOfShape I E]
    (G : C ⥤ D) (H : D ⥤ E) (K : C ⥤ E)
    [PreservesColimitsOfShape (Discrete I) G] [PreservesColimitsOfShape (Discrete I) H]
    [PreservesColimitsOfShape (Discrete I) K] (e : G ⋙ H ≅ K)
    (A : I → C) (A' : I → D) (A'' : I → E)
    (a : ∀ i, G.obj (A i) ⟶ A' i) (b : ∀ i, H.obj (A' i) ⟶ A'' i)
    (c : ∀ i, K.obj (A i) ⟶ A'' i)
    (h : ∀ i, c i = e.inv.app (A i) ≫ H.map (a i) ≫ b i) :
    inv (sigmaComparison K A) ≫ Limits.Sigma.map c =
      e.inv.app (∐ A) ≫ H.map (inv (sigmaComparison G A) ≫ Limits.Sigma.map a) ≫
        inv (sigmaComparison H A') ≫ Limits.Sigma.map b := by
  apply (cancel_epi (sigmaComparison K A)).1
  simp only [IsIso.hom_inv_id_assoc]
  apply Limits.Sigma.hom_ext
  intro i
  rw [Limits.Sigma.ι_map, ι_comp_sigmaComparison_assoc]
  have naturality : K.map (Limits.Sigma.ι A i) ≫ e.inv.app (∐ A) =
      e.inv.app (A i) ≫ H.map (G.map (Limits.Sigma.ι A i)) := e.inv.naturality _
  rw [← Category.assoc, naturality, Category.assoc, ← H.map_comp_assoc,
    sumTransition_include, H.map_comp, Category.assoc, sumTransition_include, h i]
  simp only [Category.assoc]

/-- A transition compatible with an epimorphic image of a quotient
projection is the identity constraint whenever its generator transition
is that constraint. Cancelling the mapped projection proves uniqueness. -/
theorem quotientTransition_id {C : Type*} [Category C] (G : C ⥤ C) (e : G ≅ 𝟭 C)
    {M Q : C} (π : M ⟶ Q) [Epi (G.map π)] (a : G.obj M ⟶ M) (b : G.obj Q ⟶ Q)
    (h : G.map π ≫ b = a ≫ π) (ha : a = e.hom.app M) : b = e.hom.app Q := by
  apply (cancel_epi (G.map π)).1
  rw [h, ha]
  exact (e.hom.naturality π).symm

/-- A generator composition law descends to compatible quotient
transitions when `K` sends the original projection to an epimorphism.
The resulting quotient transition is the inverse composition constraint,
followed by `H` applied to the first transition and then the second. -/
theorem quotientTransition_comp {C D E : Type*} [Category C] [Category D] [Category E]
    (G : C ⥤ D) (H : D ⥤ E) (K : C ⥤ E) (e : G ⋙ H ≅ K)
    {M₂ Q₂ : C} {M₁ Q₁ : D} {M₀ Q₀ : E}
    (π₂ : M₂ ⟶ Q₂) (π₁ : M₁ ⟶ Q₁) (π₀ : M₀ ⟶ Q₀) [Epi (K.map π₂)]
    (a₂ : G.obj M₂ ⟶ M₁) (b₂ : G.obj Q₂ ⟶ Q₁)
    (a₁ : H.obj M₁ ⟶ M₀) (b₁ : H.obj Q₁ ⟶ Q₀)
    (a : K.obj M₂ ⟶ M₀) (b : K.obj Q₂ ⟶ Q₀)
    (h₂ : G.map π₂ ≫ b₂ = a₂ ≫ π₁) (h₁ : H.map π₁ ≫ b₁ = a₁ ≫ π₀)
    (h : K.map π₂ ≫ b = a ≫ π₀) (ha : a = e.inv.app M₂ ≫ H.map a₂ ≫ a₁) :
    b = e.inv.app Q₂ ≫ H.map b₂ ≫ b₁ := by
  apply (cancel_epi (K.map π₂)).1
  calc
    K.map π₂ ≫ b = a ≫ π₀ := h
    _ = e.inv.app M₂ ≫ H.map a₂ ≫ H.map π₁ ≫ b₁ := by
      rw [ha]
      simp only [Category.assoc]
      rw [← h₁]
    _ = e.inv.app M₂ ≫ H.map (a₂ ≫ π₁) ≫ b₁ := by
      rw [H.map_comp]
      simp only [Category.assoc]
    _ = e.inv.app M₂ ≫ H.map (G.map π₂ ≫ b₂) ≫ b₁ := by rw [h₂]
    _ = (e.inv.app M₂ ≫ H.map (G.map π₂)) ≫ H.map b₂ ≫ b₁ := by
      rw [H.map_comp]
      simp only [Category.assoc]
    _ = (K.map π₂ ≫ e.inv.app Q₂) ≫ H.map b₂ ≫ b₁ := by
      rw [e.inv.naturality]
      rfl
    _ = K.map π₂ ≫ (e.inv.app Q₂ ≫ H.map b₂ ≫ b₁) := by simp only [Category.assoc]

/-- Interpret the original written linear syntax as actual sheaf maps.
The primitive constructor reads the original operation; sums, scalars,
tensors, symmetry and associativity use their actual sheaf operations. -/
def PrimitiveStructureOnStack.sheafLinearExpression (B : PrimitiveStructureOnStack F k)
    (T : CoGrothendieck F) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    {p q : LinearInputType B.ModuleSort B.SetSort}
    (e : LinearExpression (k := k) B.ModuleSort B.SetSort B.linearSignature p q) :
    linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) hD p ⟶
      linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) hD q := by
  classical
  induction e with
  | primitive o => exact B.operation T hD o
  | identity p => exact 𝟙 _
  | zero p q => exact 0
  | compose e f he hf => exact he ≫ hf
  | add e f he hf => exact he + hf
  | scale a e he =>
      exact scaleModuleSheafMap
        (((B.baseMap T).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom) a) he
  | tensor e f he hf => exact tensorModuleMap he hf
  | «include» I p i =>
      exact Sigma.ι
        (fun j => linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) hD (p j)) i
  | sumMap I p q f hf => exact Sigma.desc hf
  | swap p q => exact (tensorModuleComm _ _).hom
  | associate p q r => exact (tensorModuleAssoc _ _ _).hom
  | associateInv p q r => exact (tensorModuleAssoc _ _ _).inv

/-- Every written linear expression preserves the original structural
comparison. This is derived from the primitive operation squares and base
coefficient compatibility, for every constructor and every test morphism. -/
theorem PrimitiveStructureOnStack.sheafLinearExpression_natural (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (preserves : B.PreservesOperations)
    (compatible : B.BaseCompatible) {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit)
    {p q : LinearInputType B.ModuleSort B.SetSort}
    (e : LinearExpression (k := k) B.ModuleSort B.SetSort B.linearSignature p q) :
    (Scheme.Modules.pullback f.base).map (B.sheafLinearExpression T hD e) ≫
        B.typeTransition admissible f hD hD' q =
      B.typeTransition admissible f hD hD' p ≫ B.sheafLinearExpression T' hD' e := by
  classical
  let A := fun p => linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T) hD p
  let A' := fun p => linearTypeSheaf (fun s => (B.moduleCarrier s).module T') (B.setCarrier T') hD' p
  let G := Scheme.Modules.pullback f.base
  let τ := fun p => B.typeTransition admissible f hD hD' p
  induction e with
  | primitive o => exact preserves admissible f hD hD' o
  | identity p =>
      change G.map (𝟙 (A p)) ≫ τ p = τ p ≫ 𝟙 (A' p)
      rw [G.map_id, Category.id_comp, Category.comp_id]
  | zero p q =>
      change G.map (0 : A p ⟶ A q) ≫ τ q = τ p ≫ (0 : A' p ⟶ A' q)
      rw [G.map_zero, zero_comp, comp_zero]
  | @compose p q r e g he hg =>
      change G.map (B.sheafLinearExpression T hD e ≫ B.sheafLinearExpression T hD g) ≫ τ r =
        τ p ≫ (B.sheafLinearExpression T' hD' e ≫ B.sheafLinearExpression T' hD' g)
      rw [G.map_comp, Category.assoc, hg, ← Category.assoc, he, Category.assoc]
  | @add p q e g he hg =>
      change G.map (B.sheafLinearExpression T hD e + B.sheafLinearExpression T hD g) ≫ τ q =
        τ p ≫ (B.sheafLinearExpression T' hD' e + B.sheafLinearExpression T' hD' g)
      rw [G.map_add, Preadditive.add_comp, he, hg, Preadditive.comp_add]
  | @scale p q a e he =>
      change G.map (scaleModuleSheafMap
        (((B.baseMap T).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom) a)
        (B.sheafLinearExpression T hD e)) ≫ τ q =
          τ p ≫ scaleModuleSheafMap
            (((B.baseMap T').appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom) a)
            (B.sheafLinearExpression T' hD' e)
      rw [pullback_scaleModuleSheafMap, originalScalarSection_natural B compatible f a,
        scaleModuleSheafMap_comp_right, he, ← scaleModuleSheafMap_comp_left]
  | @tensor p p' q q' e g he hg =>
      exact tensorTransition_tensor f.base (A p) (A p') (A q) (A q')
        (A' p) (A' p') (A' q) (A' q')
        (B.sheafLinearExpression T hD e) (B.sheafLinearExpression T hD g)
        (B.sheafLinearExpression T' hD' e) (B.sheafLinearExpression T' hD' g)
        (τ p) (τ p') (τ q) (τ q') he hg
  | «include» I p i =>
      exact sumTransition_include G (fun i => A (p i)) (fun i => A' (p i))
        (fun i => τ (p i)) i
  | sumMap I p q e he =>
      exact sumTransition_desc G (fun i => A (p i)) (fun i => A' (p i))
        (fun i => τ (p i)) (τ q) (fun i => B.sheafLinearExpression T hD (e i))
          (fun i => B.sheafLinearExpression T' hD' (e i)) he
  | swap p q => exact tensorTransition_comm f.base (A p) (A q) (A' p) (A' q) (τ p) (τ q)
  | associate p q r =>
      exact tensorTransition_assoc f.base (A p) (A q) (A r) (A' p) (A' q) (A' r) (τ p) (τ q) (τ r)
  | associateInv p q r =>
      exact mapIso_inv_square G (tensorModuleAssoc (A p) (A q) (A r))
        (tensorModuleAssoc (A' p) (A' q) (A' r))
        (τ (.tensor (.tensor p q) r)) (τ (.tensor p (.tensor q r)))
        (tensorTransition_assoc f.base (A p) (A q) (A r) (A' p) (A' q) (A' r) (τ p) (τ q) (τ r))

/-- The actual sheaf interpretation of the written syntax agrees with its
original affine interpretation through the specified affine comparisons. -/
theorem PrimitiveStructureOnStack.sheafLinearExpression_affine (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    {p q : LinearInputType B.ModuleSort B.SetSort}
    (e : LinearExpression (k := k) B.ModuleSort B.SetSort B.linearSignature p q) :
    letI := B.affineAlgebra T U
    ((B.sheafLinearExpression T c.carriers_locallySplit e).val.app (op U.1)).hom.comp
        (B.affineTypeEquiv admissible T c U p).toLinearMap =
      (B.affineTypeEquiv admissible T c U q).toLinearMap.comp
        (e.eval (B.affineOperations admissible T c U)) := by
  classical
  letI := B.affineAlgebra T U
  let A := fun p => linearTypeSheaf (fun s => (B.moduleCarrier s).module T)
    (B.setCarrier T) c.carriers_locallySplit p
  let a := fun p => B.affineTypeEquiv admissible T c U p
  let ops := B.affineOperations admissible T c U
  induction e with
  | primitive o =>
      ext x
      change (B.operation T c.carriers_locallySplit o).val.app (op U.1) (a _ x) =
        a _ ((a _).symm ((B.operation T c.carriers_locallySplit o).val.app (op U.1) (a _ x)))
      exact ((a _).apply_symm_apply _).symm
  | identity p => rfl
  | zero p q =>
      ext x
      change 0 = a q 0
      exact (map_zero (a q)).symm
  | @compose p q r e g he hg =>
      change (((B.sheafLinearExpression T c.carriers_locallySplit g).val.app (op U.1)).hom.comp
        ((B.sheafLinearExpression T c.carriers_locallySplit e).val.app (op U.1)).hom).comp
          (a p).toLinearMap = (a r).toLinearMap.comp ((g.eval ops).comp (e.eval ops))
      rw [LinearMap.comp_assoc, he, ← LinearMap.comp_assoc, hg, LinearMap.comp_assoc]
  | @add p q e g he hg =>
      change (((B.sheafLinearExpression T c.carriers_locallySplit e).val.app (op U.1)).hom +
        ((B.sheafLinearExpression T c.carriers_locallySplit g).val.app (op U.1)).hom).comp
          (a p).toLinearMap = (a q).toLinearMap.comp (e.eval ops + g.eval ops)
      rw [LinearMap.add_comp, he, hg, LinearMap.comp_add]
  | @scale p q r e he =>
      ext x
      change (algebraMap k Γ(T.base, U.1) r) •
        ((B.sheafLinearExpression T c.carriers_locallySplit e).val.app (op U.1)).hom (a p x) =
          a q ((algebraMap k Γ(T.base, U.1) r) • e.eval ops x)
      rw [(a q).map_smul]
      exact congrArg (fun z => (algebraMap k Γ(T.base, U.1) r) • z)
        (LinearMap.congr_fun he x)
  | @tensor p p' q q' e g he hg =>
      change (_ : (p.interpret (B.affineCarriers T c U) ⊗[Γ(T.base, U.1)]
        q.interpret (B.affineCarriers T c U)) →ₗ[Γ(T.base, U.1)]
          (A (.tensor p' q')).val.obj (op U.1)) = _
      apply TensorProduct.ext' (R := Γ(T.base, U.1)) (R₂ := Γ(T.base, U.1))
      intro x y
      change (tensorModuleMap (B.sheafLinearExpression T c.carriers_locallySplit e)
        (B.sheafLinearExpression T c.carriers_locallySplit g)).val.app (op U.1)
          (a (.tensor p q) (x ⊗ₜ[Γ(T.base, U.1)] y)) =
        a (.tensor p' q') ((TensorProduct.map (e.eval ops) (g.eval ops)) (x ⊗ₜ[Γ(T.base, U.1)] y))
      rw [B.affineTypeEquiv_tensor_pure, TensorProduct.map_tmul,
        B.affineTypeEquiv_tensor_pure, tensorModuleMap_pure]
      exact congrArg₂ (tensorModulePure (A p') (A q') (op U.1))
        (LinearMap.congr_fun he x) (LinearMap.congr_fun hg y)
  | «include» I p i =>
      ext x
      exact (B.affineTypeEquiv_sum_single admissible T c U p i x).symm
  | sumMap I p q e he =>
      apply DFinsupp.lhom_ext
      intro i x
      change (Sigma.desc (fun i => B.sheafLinearExpression T c.carriers_locallySplit (e i))).val.app
          (op U.1) (a (.sum I p) (DFinsupp.single i x)) =
        a q ((DFinsupp.lsum (R := Γ(T.base, U.1)) Γ(T.base, U.1)
          (fun i => (e i).eval ops)) (DFinsupp.single i x))
      rw [B.affineTypeEquiv_sum_single, DFinsupp.lsum_single]
      have h := congrArg (fun f : A (p i) ⟶ A q => f.val.app (op U.1) (a (p i) x))
        (Sigma.ι_desc (fun i => B.sheafLinearExpression T c.carriers_locallySplit (e i)) i)
      exact h.trans (LinearMap.congr_fun (he i) x)
  | swap p q =>
      change (_ : (p.interpret (B.affineCarriers T c U) ⊗[Γ(T.base, U.1)]
        q.interpret (B.affineCarriers T c U)) →ₗ[Γ(T.base, U.1)]
          (A (.tensor q p)).val.obj (op U.1)) = _
      apply TensorProduct.ext' (R := Γ(T.base, U.1)) (R₂ := Γ(T.base, U.1))
      intro x y
      change (tensorModuleComm (A p) (A q)).hom.val.app (op U.1)
        (a (.tensor p q) (x ⊗ₜ[Γ(T.base, U.1)] y)) =
          a (.tensor q p) ((TensorProduct.comm Γ(T.base, U.1) _ _) (x ⊗ₜ[Γ(T.base, U.1)] y))
      rw [B.affineTypeEquiv_tensor_pure, TensorProduct.comm_tmul,
        B.affineTypeEquiv_tensor_pure, tensorModuleComm_pure]
  | associate p q r =>
      change (_ : ((p.interpret (B.affineCarriers T c U) ⊗[Γ(T.base, U.1)]
        q.interpret (B.affineCarriers T c U)) ⊗[Γ(T.base, U.1)]
          r.interpret (B.affineCarriers T c U)) →ₗ[Γ(T.base, U.1)]
            (A (.tensor p (.tensor q r))).val.obj (op U.1)) = _
      apply TensorProduct.ext_threefold (R := Γ(T.base, U.1)) (R₂ := Γ(T.base, U.1))
      intro x y z
      change (tensorModuleAssoc (A p) (A q) (A r)).hom.val.app (op U.1)
        (a (.tensor (.tensor p q) r) ((x ⊗ₜ[Γ(T.base, U.1)] y) ⊗ₜ[Γ(T.base, U.1)] z)) =
        a (.tensor p (.tensor q r)) ((TensorProduct.assoc Γ(T.base, U.1) _ _ _)
          ((x ⊗ₜ[Γ(T.base, U.1)] y) ⊗ₜ[Γ(T.base, U.1)] z))
      rw [B.affineTypeEquiv_tensor_pure, B.affineTypeEquiv_tensor_pure,
        TensorProduct.assoc_tmul, B.affineTypeEquiv_tensor_pure,
        B.affineTypeEquiv_tensor_pure]
      exact tensorModuleAssoc_pure (A p) (A q) (A r) (op U.1) (a p x) (a q y) (a r z)
  | associateInv p q r =>
      change (_ : (p.interpret (B.affineCarriers T c U) ⊗[Γ(T.base, U.1)]
        (q.interpret (B.affineCarriers T c U) ⊗[Γ(T.base, U.1)]
          r.interpret (B.affineCarriers T c U))) →ₗ[Γ(T.base, U.1)]
            (A (.tensor (.tensor p q) r)).val.obj (op U.1)) = _
      apply TensorProduct.ext_threefold' (R := Γ(T.base, U.1)) (R₂ := Γ(T.base, U.1))
      intro x y z
      change (tensorModuleAssoc (A p) (A q) (A r)).inv.val.app (op U.1)
        (a (.tensor p (.tensor q r)) (x ⊗ₜ[Γ(T.base, U.1)] (y ⊗ₜ[Γ(T.base, U.1)] z))) =
        a (.tensor (.tensor p q) r) ((TensorProduct.assoc Γ(T.base, U.1) _ _ _).symm
          (x ⊗ₜ[Γ(T.base, U.1)] (y ⊗ₜ[Γ(T.base, U.1)] z)))
      rw [B.affineTypeEquiv_tensor_pure, B.affineTypeEquiv_tensor_pure,
        TensorProduct.assoc_symm_tmul, B.affineTypeEquiv_tensor_pure,
        B.affineTypeEquiv_tensor_pure]
      exact tensorModuleAssoc_inv_pure (A p) (A q) (A r) (op U.1) (a p x) (a q y) (a r z)

/-- The original sheaf interpretation of one written related quantity type.
It is the actual cokernel of its original written differential, formed
directly from primitive sheaves before the total quantity module. -/
def originalQuantityTypeSheaf (B : PrimitiveStructureOnStack F k)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature) (T : CoGrothendieck F)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit) : T.base.Modules :=
  cokernel (B.sheafLinearExpression T hD p.differential)

/-- The original related quantity type is quasi-coherent, by closure of
the actual linear sheaf interpretation and actual cokernel. -/
theorem originalQuantityTypeSheaf_quasiCoherent (B : PrimitiveStructureOnStack F k)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature) (T : CoGrothendieck F)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hE : ∀ s, IsQuasiCoherentModule ((B.moduleCarrier s).module T)) :
    IsQuasiCoherentModule (originalQuantityTypeSheaf B p T hD) :=
  IsQuasiCoherentModule.cokernel _
    (linearTypeSheaf_quasiCoherent _ _ hD hE p.relations)
    (linearTypeSheaf_quasiCoherent _ _ hD hE p.generators)

/-- The written relation quotient is the actual affine sections of its
sheaf cokernel. The comparison uses the original differential and its
original affine interpretation, including every relation. -/
def PrimitiveStructureOnStack.quantityTypeAffineIso (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature) :
    letI := B.affineAlgebra T U
    p.module (B.affineCarriers T c U) (B.affineOperations admissible T c U) ≅
      (SheafOfModules.evaluation T.base.ringCatSheaf (op U.1)).obj
        (originalQuantityTypeSheaf B p T c.carriers_locallySplit) := by
  letI := B.affineAlgebra T U
  let G := SheafOfModules.evaluation T.base.ringCatSheaf (op U.1)
  letI : G.PreservesZeroMorphisms := affineModuleEvaluation_preservesZero T.base U.1
  let d := B.sheafLinearExpression T c.carriers_locallySplit p.differential
  let d₀ := ModuleCat.ofHom (p.differential.eval (B.affineOperations admissible T c U))
  let e₁ := (B.affineTypeEquiv admissible T c U p.relations).toModuleIso
  let e₀ := (B.affineTypeEquiv admissible T c U p.generators).toModuleIso
  have comm : d₀ ≫ e₀.hom = e₁.hom ≫ G.map d := by
    ext x
    exact (LinearMap.congr_fun (B.sheafLinearExpression_affine admissible T c U p.differential) x).symm
  haveI : IsIso (cokernelComparison d G) :=
    affineOpenSections_cokernelComparison_isIso U d
      (linearTypeSheaf_quasiCoherent _ _ c.carriers_locallySplit
        (fun s => (admissible.1 s).1 T) p.relations)
      (linearTypeSheaf_quasiCoherent _ _ c.carriers_locallySplit
        (fun s => (admissible.1 s).1 T) p.generators)
  exact (ModuleCat.cokernelIsoRangeQuotient d₀).symm ≪≫
    cokernel.mapIso d₀ (G.map d) e₁ e₀ comm ≪≫ asIso (cokernelComparison d G)

/-- The cokernel isomorphism built from preservation by `G` and an
isomorphism of the defining arrows carries the mapped cokernel projection
to the target projection after the codomain isomorphism `j`. This fixes
its action on quotient generators. -/
private theorem cokernelPullbackIso_π {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasCokernels C] [HasCokernels D]
    (G : C ⥤ D) [G.PreservesZeroMorphisms] {M N : C} {M' N' : D}
    (d : M ⟶ N) (d' : M' ⟶ N') [PreservesColimit (parallelPair d 0) G]
    (i : G.obj M ≅ M') (j : G.obj N ≅ N') (h : G.map d ≫ j.hom = i.hom ≫ d') :
    G.map (cokernel.π d) ≫
        ((PreservesCokernel.iso G d) ≪≫ cokernel.mapIso (G.map d) d' i j h).hom =
      j.hom ≫ cokernel.π d' := by
  rw [Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.mapIso_hom]
  exact cokernel.π_desc _ _ _

/-- Pullback of an original related quantity type is the actual
cokernel comparison induced by its written differential and the original
input comparisons. All endpoint comparisons have been proved invertible. -/
def PrimitiveStructureOnStack.quantityTypePullbackIso (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (preserves : B.PreservesOperations)
    (compatible : B.BaseCompatible) {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature) :
    (Scheme.Modules.pullback f.base).obj (originalQuantityTypeSheaf B p T hD) ≅
      originalQuantityTypeSheaf B p T' hD' := by
  haveI : IsIso (B.typeTransition admissible f hD hD' p.relations) :=
    B.typeTransition_isIso admissible f hD hD' p.relations
  haveI : IsIso (B.typeTransition admissible f hD hD' p.generators) :=
    B.typeTransition_isIso admissible f hD hD' p.generators
  exact PreservesCokernel.iso (Scheme.Modules.pullback f.base) (B.sheafLinearExpression T hD p.differential) ≪≫
    cokernel.mapIso _ (B.sheafLinearExpression T' hD' p.differential)
      (asIso (B.typeTransition admissible f hD hD' p.relations))
      (asIso (B.typeTransition admissible f hD hD' p.generators))
      (B.sheafLinearExpression_natural admissible preserves compatible f hD hD' p.differential)

/-- The actual quantity-type comparison retains the original cokernel
projection, which fixes its structural transport on every generator. -/
theorem PrimitiveStructureOnStack.quantityTypePullbackIso_π (B : PrimitiveStructureOnStack F k)
    (admissible : B.HasAdmissibleCarriers) (preserves : B.PreservesOperations)
    (compatible : B.BaseCompatible) {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature) :
    (Scheme.Modules.pullback f.base).map (cokernel.π (B.sheafLinearExpression T hD p.differential)) ≫
        (B.quantityTypePullbackIso admissible preserves compatible f hD hD' p).hom =
      B.typeTransition admissible f hD hD' p.generators ≫
        cokernel.π (B.sheafLinearExpression T' hD' p.differential) := by
  haveI : IsIso (B.typeTransition admissible f hD hD' p.relations) :=
    B.typeTransition_isIso admissible f hD hD' p.relations
  haveI : IsIso (B.typeTransition admissible f hD hD' p.generators) :=
    B.typeTransition_isIso admissible f hD hD' p.generators
  exact cokernelPullbackIso_π (Scheme.Modules.pullback f.base) _ _
    (asIso (B.typeTransition admissible f hD hD' p.relations))
    (asIso (B.typeTransition admissible f hD hD' p.generators))
    (B.sheafLinearExpression_natural admissible preserves compatible f hD hD' p.differential)

/-- Theorem 6.10 input: a small fixed quantity/Law syntax over the original
primitive sheaves, together with its declared allowed set inputs. -/
structure StackQuantityProblem (B : PrimitiveStructureOnStack F k) where
  quantities : QuantitySignature k B.ModuleSort B.SetSort B.linearSignature
  laws : WrittenQuantityLaws B.setSignature quantities
  allowedInputSheaf (T : CoGrothendieck F) (l : laws.Law) : FppfSetCarrier T.base
  allowedInputMap (T : CoGrothendieck F) (l : laws.Law) :
    allowedInputSheaf T l ⟶ Limits.piObj (fun i => B.setCarrier T ((laws.inputs l).setType i))
  allowedInputTransition {T T' : CoGrothendieck F} (f : T' ⟶ T) (l : laws.Law) :
    (fppfTopology.overMapPullback (Type u) f.base).obj (allowedInputSheaf T l) ⟶ allowedInputSheaf T' l

variable {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B)

/-- Original quantities with values in an arbitrary module sheaf. This
retains the per-quantity input types rather than using the total descended Q. -/
abbrev OriginalQuantitiesWithValues (T : CoGrothendieck F)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit) (N : T.base.Modules) :=
  ∀ q, originalQuantityTypeSheaf B (P.quantities.type q) T hD ⟶ N

/-- The total original quantity module on one test is the actual
coproduct of its written related quantity types, with no finite syntax
restriction. Its structural comparisons are constructed separately. -/
def originalQuantityCoproduct (T : CoGrothendieck F)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit) : T.base.Modules :=
  ∐ (fun q => originalQuantityTypeSheaf B (P.quantities.type q) T hD)

/-- The constructed local quantity module has the original arbitrary-value
universal property, by the actual sheaf coproduct. -/
def originalQuantityCoproductHomEquiv (T : CoGrothendieck F)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit) (N : T.base.Modules) :
    (originalQuantityCoproduct P T hD ⟶ N) ≃ OriginalQuantitiesWithValues P T hD N where
  toFun f q := Sigma.ι (fun q => originalQuantityTypeSheaf B (P.quantities.type q) T hD) q ≫ f
  invFun q := Sigma.desc q
  left_inv f := by apply Sigma.hom_ext; intro q; simp
  right_inv q := by funext j; simp

/-- The coproduct's original arbitrary-value universal property is
natural in the value module, with the actual postcomposition maps. -/
theorem originalQuantityCoproductHomEquiv_postcompose (T : CoGrothendieck F)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit) {N N' : T.base.Modules}
    (f : N ⟶ N') (q : originalQuantityCoproduct P T hD ⟶ N) :
    originalQuantityCoproductHomEquiv P T hD N' (q ≫ f) =
      fun j => originalQuantityCoproductHomEquiv P T hD N q j ≫ f := by
  funext j
  change Sigma.ι (fun q => originalQuantityTypeSheaf B (P.quantities.type q) T hD) j ≫ (q ≫ f) =
    (Sigma.ι (fun q => originalQuantityTypeSheaf B (P.quantities.type q) T hD) j ≫ q) ≫ f
  exact (Category.assoc _ _ _).symm

/-- The actual local quantity coproduct is quasi-coherent when the
original primitive module carriers are quasi-coherent. -/
theorem originalQuantityCoproduct_quasiCoherent (T : CoGrothendieck F)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hE : ∀ s, IsQuasiCoherentModule ((B.moduleCarrier s).module T)) :
    IsQuasiCoherentModule (originalQuantityCoproduct P T hD) :=
  MinimalScheme.coproduct_quasiCoherent _
    (fun q => originalQuantityTypeSheaf_quasiCoherent B (P.quantities.type q) T hD hE)

/-- Allowed set inputs are genuine subsheaves and are preserved by the
original structural transitions; this contains no quantity/Law conclusion. -/
def StackQuantityProblem.HasCompatibleLawInputs : Prop :=
  (∀ T l, Mono (P.allowedInputMap T l)) ∧
  (∀ {T T' : CoGrothendieck F} (f : T' ⟶ T) l, IsIso (P.allowedInputTransition f l)) ∧
  (∀ {T T' : CoGrothendieck F} (f : T' ⟶ T) l,
    (fppfTopology.overMapPullback (Type u) f.base).map (P.allowedInputMap T l) ≫
      B.setInputTransition f ((P.laws.inputs l).setType) =
        P.allowedInputTransition f l ≫ P.allowedInputMap T' l)

/-- The primitive requirements from Definition 6.9, kept apart from all
constructed quantity modules, ideals and representing objects. -/
def StackQuantityProblem.Valid : Prop :=
  B.HasAdmissibleCarriers ∧ B.PreservesOperations ∧ B.PreservesSetOperations ∧
    B.SetTransitionsCoherent ∧ B.BaseCompatible ∧ P.HasCompatibleLawInputs

/-- The local quantity coproduct has its actual pullback comparison,
assembled from the written quantity-type cokernel comparisons. -/
def originalQuantityCoproductPullbackIso (valid : P.Valid) {T T' : CoGrothendieck F}
    (f : T' ⟶ T) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit) :
    (Scheme.Modules.pullback f.base).obj (originalQuantityCoproduct P T hD) ≅
      originalQuantityCoproduct P T' hD' :=
  (asIso (sigmaComparison (Scheme.Modules.pullback f.base)
    (fun q => originalQuantityTypeSheaf B (P.quantities.type q) T hD))).symm ≪≫
      Limits.Sigma.mapIso (fun q => B.quantityTypePullbackIso valid.1 valid.2.1 valid.2.2.2.2.1
        f hD hD' (P.quantities.type q))

/-- The allowed set-input subsets on the same common splitting chart.
Their agreement with the original subsheaves is a separate condition below. -/
structure CommonLawSplittingChart (P : StackQuantityProblem B) (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) where
  allowedLabels (l : P.laws.Law) : Set (∀ i, c.Label ((P.laws.inputs l).setType i))

/-- The inclusion of a declared subset into the split input-tuple sheaf. -/
def CommonLawSplittingChart.allowedSheafMap {P : StackQuantityProblem B} {T : CoGrothendieck F}
    {c : CommonSplittingChart B T} (d : CommonLawSplittingChart P T c) (l : P.laws.Law) :
    (⟨splitSetPresheaf T.base {x // x ∈ d.allowedLabels l},
      splitSetPresheaf_isSheaf _ _⟩ : FppfSetCarrier T.base) ⟶
        Limits.piObj (fun i => B.setCarrier T ((P.laws.inputs l).setType i)) :=
  Limits.Pi.lift (fun i => ⟨splitSetMap T.base (fun x : {x // x ∈ d.allowedLabels l} => x.val i) ≫
    (c.split ((P.laws.inputs l).setType i)).inv⟩)

/-- The prescribed relation subset is exactly the original set-input
subsheaf under the common splitting, rather than merely a subset of its sections. -/
def CommonLawSplittingChart.PreservesInputs {P : StackQuantityProblem B} {T : CoGrothendieck F}
    {c : CommonSplittingChart B T} (d : CommonLawSplittingChart P T c) : Prop :=
  ∀ l, ∃ e : P.allowedInputSheaf T l ≅
    (⟨splitSetPresheaf T.base {x // x ∈ d.allowedLabels l},
      splitSetPresheaf_isSheaf _ _⟩ : FppfSetCarrier T.base),
    e.hom ≫ d.allowedSheafMap l = P.allowedInputMap T l

/-- Definition 6.9's single common fppf refinement of a representable
atlas. Every sort, operation and allowed input subset splits on these same
cover pieces. No countable or finite intersection of unrelated covers is used. -/
structure CommonSplittingAtlas (P : StackQuantityProblem B) where
  chart : Scheme.{u}
  point : F.obj (.mk (op chart))
  cover : FppfCover.{u,u} chart
  splitting (i : cover.I₀) : CommonSplittingChart B (CoGrothendieck.domainCartesianLift point (cover.f i))
  lawSplitting (i : cover.I₀) :
    CommonLawSplittingChart P (CoGrothendieck.domainCartesianLift point (cover.f i)) (splitting i)

/-- The original atlas condition and common splitting requirements from
Definition 6.9. It does not assert existence of Q, I, C or their comparisons. -/
def CommonSplittingAtlas.IsValid {P : StackQuantityProblem B} (A : CommonSplittingAtlas P) : Prop :=
  F.IsStack fppfTopology ∧ (∀ T : Scheme.{u}, IsGroupoid (F.obj (.mk (op T)))) ∧
  StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F A.point)
    (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f ∧ Surjective f) ∧
  (∀ i, (A.splitting i).PreservesOperations) ∧
  (∀ i, (A.lawSplitting i).PreservesInputs)

/-- The allowed local set tuples are read from the original subsheaf,
rather than supplied separately on unrelated charts. -/
def StackQuantityProblem.allowedSets (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens)
    (l : P.laws.Law) :
    Set (∀ i, (B.affineCarriers T c U).setCarrier ((P.laws.inputs l).setType i)) :=
  d.allowedLabels l

/-- The original common atlas already makes every carrier over its
chart locally split: the original Cartesian transition transports the
specified splitting on each of the same covering pieces. -/
theorem CommonSplittingAtlas.chartCarriers_locallySplit (A : CommonSplittingAtlas P)
    (admissible : B.HasAdmissibleCarriers) (j : B.SetSort) :
    (B.setCarrier (⟨A.chart, A.point⟩ : CoGrothendieck F) j).IsLocallySplit := by
  refine ⟨A.cover, fun i => ⟨(A.splitting i).Label j, ⟨?_⟩⟩⟩
  let f := CoGrothendieck.cartesianLift A.point (A.cover.f i)
  haveI : IsIso (B.setTransition f j) := admissible.2 f j
  exact (sheafToPresheaf _ _).mapIso (asIso (B.setTransition f j)) ≪≫ (A.splitting i).split j

/-- The representable fppf-surjective original atlas gives actual local
lifts of every test structure, on a single fppf cover of that test scheme. -/
private theorem commonAtlas_localLift (A : CommonSplittingAtlas P) (hA : A.IsValid)
    (T : CoGrothendieck F) :
    ∃ cover : FppfCover.{u,u} T.base, ∀ i, ∃ q : cover.X i ⟶ A.chart,
      Nonempty ((F.map q.op.toLoc).toFunctor.obj A.point ≅
        (F.map (cover.f i).op.toLoc).toFunctor.obj T.fiber) := by
  obtain ⟨r, hr⟩ := hA.2.2.1 T.base T.fiber
  letI : Flat r.projection := hr.1
  letI : LocallyOfFinitePresentation r.projection := hr.2.1
  letI : Surjective r.projection := hr.2.2
  let cover : FppfCover.{u,u} T.base :=
    Precoverage.ZeroHypercover.singleton r.projection
      ((Scheme.singleton_mem_precoverage_iff FppfComponent r.projection).2
        ⟨r.projection.surjective, ⟨inferInstance, inferInstance⟩⟩)
  refine ⟨cover, fun i => ?_⟩
  let z := (r.equivalence.hom.app (.mk (op r.total))).toFunctor.obj ⟨⟨𝟙 r.total⟩⟩
  have hp : z.obj.right.down.as = r.projection := by
    have eq := Discrete.eq_of_hom
      ((r.over.hom.as.app (.mk (op r.total))).toNatTrans.app ⟨⟨𝟙 r.total⟩⟩)
    simpa [z, StackGeometry.twoFiberProjection₂, StackGeometry.representedSchemeMap,
      StackGeometry.liftedDiscrete] using eq
  haveI : IsIso z.obj.hom := z.property
  have he : ((StackGeometry.schemePoint F T.fiber).app (.mk (op r.total))).toFunctor.obj z.obj.right =
      (F.map r.projection.op.toLoc).toFunctor.obj T.fiber := by
    change (F.map z.obj.right.down.as.op.toLoc).toFunctor.obj T.fiber = _
    rw [hp]
  exact ⟨z.obj.left.down.as, ⟨asIso z.obj.hom ≪≫ eqToIso he⟩⟩

/-- Original Cartesian set transitions transport local splitting along
any structural arrow, with no restriction on the test-scheme morphism. -/
theorem carrier_locallySplit_along (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (j : B.SetSort)
    (hD : (B.setCarrier T j).IsLocallySplit) : (B.setCarrier T' j).IsLocallySplit := by
  haveI : IsIso (B.setTransition f j) := admissible.2 f j
  exact (hD.pullback f.base).ofIso (asIso (B.setTransition f j))

/-- Every test structure has locally split original carriers. The proof
uses the original common splitting cover and the representable fppf-surjective
atlas; local splitting is not added as an independent hypothesis. -/
theorem CommonSplittingAtlas.carriers_locallySplit (A : CommonSplittingAtlas P)
    (hA : A.IsValid) (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (j : B.SetSort) : (B.setCarrier T j).IsLocallySplit := by
  obtain ⟨cover, lifts⟩ := commonAtlas_localLift P A hA T
  apply FppfSetCarrier.IsLocallySplit.of_cover cover
  intro i
  obtain ⟨q, ⟨e⟩⟩ := lifts i
  let S := CoGrothendieck.domainCartesianLift A.point q
  let T' := CoGrothendieck.domainCartesianLift T.fiber (cover.f i)
  have hS : (B.setCarrier S j).IsLocallySplit :=
    carrier_locallySplit_along admissible (CoGrothendieck.cartesianLift A.point q) j
      (A.chartCarriers_locallySplit P admissible j)
  let v : T' ⟶ S := (CoGrothendieck.ι F (cover.X i)).map e.inv
  have hT' : (B.setCarrier T' j).IsLocallySplit :=
    carrier_locallySplit_along admissible v j hS
  let f := CoGrothendieck.cartesianLift T.fiber (cover.f i)
  haveI : IsIso (B.setTransition f j) := admissible.2 f j
  exact hT'.ofIso (asIso (B.setTransition f j)).symm

variable (valid : P.Valid) (atlas : CommonSplittingAtlas P) (atlas_valid : atlas.IsValid)

/-- The quantity sheaf is constructed from the original syntax, sheaf sums,
tensors and cokernels and their fppf descent comparisons. -/
def StackQuantityProblem.quantitySheaf (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (atlas_valid : atlas.IsValid) : ModuleOnStackData F where
  module T := originalQuantityCoproduct P T (atlas.carriers_locallySplit P atlas_valid valid.1 T)
  transition {T T'} f := (originalQuantityCoproductPullbackIso P valid f
    (atlas.carriers_locallySplit P atlas_valid valid.1 T)
    (atlas.carriers_locallySplit P atlas_valid valid.1 T')).hom

/-- Theorem 6.10: the descended quantity module is quasi-coherent. -/
theorem StackQuantityProblem.quantitySheaf_quasiCoherent
    :
    (P.quantitySheaf valid atlas atlas_valid).IsQuasiCoherent := by
  intro T
  exact originalQuantityCoproduct_quasiCoherent P T
    (atlas.carriers_locallySplit P atlas_valid valid.1 T) (fun s => (valid.1.1 s).1 T)

/-- The constructed quantity module has invertible original pullback
comparisons on all test morphisms, including nonflat ones. -/
theorem StackQuantityProblem.quantitySheaf_isCartesian :
    (P.quantitySheaf valid atlas atlas_valid).IsCartesian := by
  intro T T' f
  change IsIso (originalQuantityCoproductPullbackIso P valid f
    (atlas.carriers_locallySplit P atlas_valid valid.1 T)
    (atlas.carriers_locallySplit P atlas_valid valid.1 T')).hom
  infer_instance

/-- The original direct sum of written relation quotients is the actual
affine sections of the total quantity sheaf. -/
def StackQuantityProblem.quantitySheafAffineEquiv
    (T : CoGrothendieck F) (c : CommonSplittingChart B T) (U : T.base.affineOpens) :
    letI := B.affineAlgebra T U
    quantityModule (B.affineOperations valid.1 T c U) P.quantities ≃ₗ[Γ(T.base, U.1)]
      ((P.quantitySheaf valid atlas atlas_valid).module T).val.obj (op U.1) := by
  classical
  letI := B.affineAlgebra T U
  let D := fun j => originalQuantityTypeSheaf B (P.quantities.type j) T c.carriers_locallySplit
  let qc : ∀ j, IsQuasiCoherentModule (D j) := fun j =>
    originalQuantityTypeSheaf_quasiCoherent B (P.quantities.type j) T c.carriers_locallySplit
      (fun s => (valid.1.1 s).1 T)
  exact (DFinsupp.mapRange.linearEquiv (fun j =>
    (B.quantityTypeAffineIso valid.1 T c U (P.quantities.type j)).toLinearEquiv)).trans
      (MinimalScheme.coproductAffineSectionsEquiv U D qc).symm

/-- Read an original quantity on a common affine splitting chart. -/
def originalCandidateOnChart (valid : P.Valid) (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    letI := B.affineAlgebra T U
    QuantityCandidate (B.affineOperations valid.1 T c U) P.quantities Γ(T.base, U.1) := by
  classical
  letI := B.affineAlgebra T U
  exact DFinsupp.lsum Γ(T.base, U.1) (fun j =>
    ((q j).val.app (op U.1)).hom.comp
      (B.quantityTypeAffineIso valid.1 T c U (P.quantities.type j)).hom.hom)

end SHIGURE.StackQuantities
