import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityAffineGenerators
import Formal.SHIGURE.Part2.StackQuantities.OriginalQuantityBilinearValues
import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleUniversal

/-! # Independent original values on affine splitting charts

Definition 6.9 specifies values before constructing a quotient: functions on
set labels, linear maps, families on small sums, and bilinear maps on tensor
inputs. `AffineInputValues` records exactly those data. Relations are checked
on the original written map. The comparison with the actual sheaf cokernel
uses `quantityTypeAffineIso`; no Hom out of a cokernel occurs in the value data.
Arbitrary value modules are allowed, without finiteness or flatness conditions.

Implementation notes: binary bilinear operations follow the binary tensor
syntax and iterate to every finite tensor. The ambient input modules of a
bilinear operation are the original linear input interpretations, never the
related quantity quotient. This retains the linearity requirements in both
variables directly.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open scoped TensorProduct Classical

universe u

variable {R : Type u} [CommRing R] {S J : Type u}
  (C : AffineCarriers R S J) (N : Type u) [AddCommGroup N] [Module R N]

/-- Definition 6.9: original affine values, independently of the related
quantity module. The tensor constructor records a genuinely bilinear map. -/
def AffineInputValues : LinearInputType S J → Type u
  | .scalar => R →ₗ[R] N
  | .module s => C.moduleCarrier s →ₗ[R] N
  | .freeSet j => C.setCarrier j → N
  | .sum I p => ∀ i : I, AffineInputValues (p i)
  | .tensor p q => p.interpret C →ₗ[R] q.interpret C →ₗ[R] N

/-- API for the original values: linear extension is uniquely determined
by the function values, small-sum components and bilinear operations. -/
def affineInputHomEquiv (p : LinearInputType S J) :
    (p.interpret C →ₗ[R] N) ≃ AffineInputValues C N p := by
  induction p with
  | scalar => exact Equiv.refl _
  | module s => exact Equiv.refl _
  | freeSet j => exact freeQuantityHomEquiv (C.setCarrier j)
  | sum I p ih =>
      exact (DFinsupp.lsum R).toEquiv.symm.trans (Equiv.piCongrRight ih)
  | tensor p q hp hq => exact (TensorProduct.lift.equiv (RingHom.id R) _ _ _).toEquiv.symm

/-- Definition 6.9, finite tensor row: the existing ordered finite-tensor
syntax represents the actual `MultilinearMap` values for every finite arity,
including nullary quantities. This connects binary syntax to the table's
finite multilinear input without a finiteness assumption on any carrier. -/
def finiteTensorMultilinearHomEquiv : {n : ℕ} → (p : Fin n → LinearInputType S J) →
    ((LinearInputType.finiteTensor (List.ofFn p)).interpret C →ₗ[R] N) ≃ₗ[R]
      MultilinearMap R (fun i => (p i).interpret C) N
  | 0, p => (LinearMap.ringLmapEquivSelf R R N).trans
      (MultilinearMap.constLinearEquivOfIsEmpty R R (fun i : Fin 0 => (p i).interpret C) N)
  | n + 1, p => by
      rw [List.ofFn_succ]
      exact (TensorProduct.lift.equiv (RingHom.id R) _ _ _).symm.trans
        ((LinearEquiv.congrRight
          (finiteTensorMultilinearHomEquiv (fun i : Fin n => p i.succ))).trans
            (multilinearCurryLeftEquiv R (fun i => (p i).interpret C) N).symm)

/-- The ordered finite tensor and the n-ary tensor in the table have the
same original values: this is the explicit Hom comparison with the existing
`tensorQuantityHomEquiv`, through the actual finite multilinear operation. -/
def finiteTensorQuantityHomComparison {n : ℕ} (p : Fin n → LinearInputType S J) :
    ((LinearInputType.finiteTensor (List.ofFn p)).interpret C →ₗ[R] N) ≃
      ((⨂[R] i, (p i).interpret C) →ₗ[R] N) :=
  (finiteTensorMultilinearHomEquiv C N p).toEquiv.trans
    (tensorQuantityHomEquiv (fun i => (p i).interpret C)).symm

variable {N' : Type u} [AddCommGroup N'] [Module R N']

/-- Postcompose the original functions and linear/bilinear values directly.
On a small sum this acts separately on every original component. -/
def AffineInputValues.postcompose (f : N →ₗ[R] N') :
    (p : LinearInputType S J) → AffineInputValues C N p → AffineInputValues C N' p
  | .scalar, v => f.comp v
  | .module _, v => f.comp v
  | .freeSet _, v => fun x => f (v x)
  | .sum _ p, v => fun i => AffineInputValues.postcompose f (p i) (v i)
  | .tensor _ _, v => v.compr₂ f

/-- Linear extension of original values commutes with postcomposition.
This proves naturality for every syntax constructor, including set and tensor. -/
theorem affineInputHomEquiv_postcompose (p : LinearInputType S J)
    (f : N →ₗ[R] N') (q : p.interpret C →ₗ[R] N) :
    affineInputHomEquiv C N' p (f.comp q) =
      AffineInputValues.postcompose C N f p (affineInputHomEquiv C N p q) := by
  induction p with
  | scalar => rfl
  | module s => rfl
  | freeSet j => rfl
  | sum I p ih =>
      funext i
      exact ih i (q.comp (DFinsupp.lsingle (R := R) (M := fun i => (p i).interpret C) i))
  | tensor p q hp hq => rfl

variable {k : Type u} [CommRing k] [Algebra k R]
  {σ : PrimitiveLinearSignature S J}

/-- Definition 6.9, relation row: original values on the input that kill
the written relation. This predicate refers to the original map, not a quotient. -/
abbrev AffineQuantityValues (ops : PrimitiveLinearInterpretation C σ)
    (p : QuantityType k S J σ) :=
  {v : AffineInputValues C N p.generators //
    ((affineInputHomEquiv C N p.generators).symm v).comp
      (p.differential.eval ops) = 0}

/-- Definition 6.9: the independent original values are naturally the maps
from the constructed affine quotient, for every value module. -/
def affineQuantityHomEquiv (ops : PrimitiveLinearInterpretation C σ)
    (p : QuantityType k S J σ) :
    (p.module C ops →ₗ[R] N) ≃ AffineQuantityValues C N ops p :=
  (cokernelQuantityHomEquiv (N := N) (p.differential.eval ops)).trans
    { toFun := fun q => ⟨affineInputHomEquiv C N p.generators q.val, by
        simpa only [Equiv.symm_apply_apply] using q.property⟩
      invFun := fun v => ⟨(affineInputHomEquiv C N p.generators).symm v.val, v.property⟩
      left_inv := by intro q; apply Subtype.ext; exact Equiv.symm_apply_apply _ _
      right_inv := by intro v; apply Subtype.ext; exact Equiv.apply_symm_apply _ _ }

/-- The linear extension of an independent value is its original map on
inputs; after the quotient comparison this is precomposition with `mkQ`. -/
theorem affineQuantityHomEquiv_linearize (ops : PrimitiveLinearInterpretation C σ)
    (p : QuantityType k S J σ) (f : p.module C ops →ₗ[R] N) :
    (affineInputHomEquiv C N p.generators).symm
      (affineQuantityHomEquiv C N ops p f).val =
        f.comp (p.differential.eval ops).range.mkQ := by
  exact Equiv.symm_apply_apply _ _

/-- Original relation-killing values remain relation-killing under an
arbitrary value-module map, by the original relation equation. -/
def AffineQuantityValues.postcompose (ops : PrimitiveLinearInterpretation C σ)
    (p : QuantityType k S J σ) (f : N →ₗ[R] N')
    (v : AffineQuantityValues C N ops p) : AffineQuantityValues C N' ops p := by
  refine ⟨AffineInputValues.postcompose C N f p.generators v.val, ?_⟩
  have e := affineInputHomEquiv_postcompose C N p.generators f
    ((affineInputHomEquiv C N p.generators).symm v.val)
  rw [Equiv.apply_symm_apply] at e
  rw [← e, Equiv.symm_apply_apply, LinearMap.comp_assoc, v.property, LinearMap.comp_zero]

/-- Definition 6.9 arbitrary-value naturality: the quotient Hom comparison
agrees with direct postcomposition of the independent original values. -/
theorem affineQuantityHomEquiv_postcompose (ops : PrimitiveLinearInterpretation C σ)
    (p : QuantityType k S J σ) (f : N →ₗ[R] N') (q : p.module C ops →ₗ[R] N) :
    affineQuantityHomEquiv C N' ops p (f.comp q) =
      AffineQuantityValues.postcompose C N ops p f (affineQuantityHomEquiv C N ops p q) := by
  apply Subtype.ext
  exact affineInputHomEquiv_postcompose C N p.generators f
    (q.comp (p.differential.eval ops).range.mkQ)

section ActualSheaf

variable {F : StackGeometry.SchemePF.{u}} {B : PrimitiveStructureOnStack F k}

/-- Definition 6.9 on an actual affine splitting chart: all original value
data correspond to maps from the affine sections of the actual sheaf cokernel.
The target is any module over the chart ring, with no quasi-coherence premise. -/
def originalQuantityAffineValuesEquiv (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature)
    (N : ModuleCat.{u} Γ(T.base, U.1)) :
    letI := B.affineAlgebra T U
    (((originalQuantityTypeSheaf B p T c.carriers_locallySplit).val.obj (op U.1))
      →ₗ[Γ(T.base, U.1)] N) ≃
      AffineQuantityValues (B.affineCarriers T c U) N
        (B.affineOperations admissible T c U) p := by
  letI := B.affineAlgebra T U
  exact (LinearEquiv.arrowCongr (B.quantityTypeAffineIso admissible T c U p).toLinearEquiv
      (LinearEquiv.refl _ _)).toEquiv.symm.trans
    (affineQuantityHomEquiv (B.affineCarriers T c U) N
      (B.affineOperations admissible T c U) p)

/-- The actual affine quotient comparison reads the original typed
input through the actual sheaf cokernel projection. Thus its value data are
connected to original generators, rather than only an abstract Hom bijection. -/
theorem originalQuantityAffineValuesEquiv_linearize (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature)
    (N : ModuleCat.{u} Γ(T.base, U.1))
    (q : (originalQuantityTypeSheaf B p T c.carriers_locallySplit).val.obj (op U.1)
      →ₗ[Γ(T.base, U.1)] N) :
    letI := B.affineAlgebra T U
    ∀ x : p.generators.interpret (B.affineCarriers T c U),
      (affineInputHomEquiv (B.affineCarriers T c U) N p.generators).symm
        (originalQuantityAffineValuesEquiv admissible T c U p N q).val x =
      q (((cokernel.π (B.sheafLinearExpression T c.carriers_locallySplit p.differential)).val.app
        (op U.1)) (B.affineTypeEquiv admissible T c U p.generators x)) := by
  letI := B.affineAlgebra T U
  intro x
  change (affineInputHomEquiv (B.affineCarriers T c U) N p.generators).symm
    (affineQuantityHomEquiv (B.affineCarriers T c U) N
      (B.affineOperations admissible T c U) p
      (q.comp (B.quantityTypeAffineIso admissible T c U p).hom.hom)).val x = _
  rw [affineQuantityHomEquiv_linearize]
  exact congrArg q (ResidualComparisons.quantityTypeAffineIso_mkQ admissible T c U p x)

/-- The finite-multilinear row of Definition 6.9 for the actual affine
sections of the constructed input sheaf, with an arbitrary value module. -/
def originalFiniteTensorAffineValuesEquiv (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    {n : ℕ} (p : Fin n → LinearInputType B.ModuleSort B.SetSort)
    (N : ModuleCat.{u} Γ(T.base, U.1)) :
    (((linearTypeSheaf (fun s => (B.moduleCarrier s).module T)
        (B.setCarrier T) c.carriers_locallySplit
          (LinearInputType.finiteTensor (List.ofFn p))).val.obj (op U.1))
      →ₗ[Γ(T.base, U.1)] N) ≃ₗ[Γ(T.base, U.1)]
      MultilinearMap Γ(T.base, U.1) (fun i => (p i).interpret (B.affineCarriers T c U)) N :=
  (LinearEquiv.arrowCongr
    (B.affineTypeEquiv admissible T c U (LinearInputType.finiteTensor (List.ofFn p)))
      (LinearEquiv.refl _ _)).symm.trans
    (finiteTensorMultilinearHomEquiv (B.affineCarriers T c U) N p)

/-- The actual affine sheaf-section comparison is natural for every
value-module map, with the original pointwise/linear/bilinear postcomposition. -/
theorem originalQuantityAffineValuesEquiv_postcompose (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature)
    (N N' : ModuleCat.{u} Γ(T.base, U.1)) (f : N →ₗ[Γ(T.base, U.1)] N')
    (q : (originalQuantityTypeSheaf B p T c.carriers_locallySplit).val.obj (op U.1)
      →ₗ[Γ(T.base, U.1)] N) :
    letI := B.affineAlgebra T U
    originalQuantityAffineValuesEquiv admissible T c U p N' (f.comp q) =
      AffineQuantityValues.postcompose (B.affineCarriers T c U) N
        (B.affineOperations admissible T c U) p f
          (originalQuantityAffineValuesEquiv admissible T c U p N q) := by
  letI := B.affineAlgebra T U
  exact affineQuantityHomEquiv_postcompose (B.affineCarriers T c U) N
    (B.affineOperations admissible T c U) p f
      (q.comp (B.quantityTypeAffineIso admissible T c U p).hom.hom)

end ActualSheaf


section GlobalValues

variable {T : Scheme.{u}} {S J : Type u}
  (E : S → Scheme.Modules.{u} T) (D : J → FppfSetCarrier T)
  (hD : ∀ j, (D j).IsLocallySplit) (N : Scheme.Modules.{u} T) (hN : IsQuasiCoherentModule N)

/-- The independent bilinear value is evaluation at the actual pure
section of the sheafified tensor, retaining both original local inputs. -/
theorem tensorModuleOriginalValuesEquiv_value {M K N : Scheme.Modules.{u} T}
    (q : tensorModule M K ⟶ N) (U : T.Opensᵒᵖ)
    (x : M.val.obj U) (y : K.val.obj U) :
    (tensorModuleOriginalValuesEquiv M K N q).value U x y =
      q.val.app U (tensorModulePure M K U x y) :=
  tensorModuleHomEquiv_pure q U x y

/-- Postcompose original bilinear section values pointwise in the target
sheaf, preserving their actual restriction compatibility. -/
def BilinearSectionValues.postcompose {M K N N' : Scheme.Modules.{u} T}
    (f : N ⟶ N') (v : BilinearSectionValues M K N) : BilinearSectionValues M K N' where
  value U := (v.value U).compr₂ (f.val.app U).hom
  naturality := by
    intro U V i x y
    change N'.val.map i (f.val.app U (v.value U x y)) =
      f.val.app V (v.value V (M.val.map i x) (K.val.map i y))
    rw [← PresheafOfModules.naturality_apply, v.naturality]

/-- The actual tensor Hom comparison postcomposes by applying the target
map to each original bilinear value on a pair of local sections. -/
theorem tensorModuleOriginalValuesEquiv_postcompose {M K N N' : Scheme.Modules.{u} T}
    (f : N ⟶ N') (q : tensorModule M K ⟶ N) :
    tensorModuleOriginalValuesEquiv M K N' (q ≫ f) =
      (tensorModuleOriginalValuesEquiv M K N q).postcompose f := by
  apply BilinearSectionValues.ext
  intro U x y
  change (tensorModuleHomEquiv M K N' (q ≫ f)).app U (x ⊗ₜ y) =
    f.val.app U ((tensorModuleHomEquiv M K N q).app U (x ⊗ₜ y))
  rw [tensorModuleHomEquiv_comp]
  rfl

/-- Original quantities on an arbitrary test scheme: functions on the
original splitting labels, original linear maps, small families, and natural
bilinear maps on local sections. The target hypothesis is discharged for
`𝒪`, which is the value sheaf required in Theorem 6.10. -/
def SheafInputValues : LinearInputType S J → Type u
  | .scalar => unitModule T ⟶ N
  | .module s => E s ⟶ N
  | .freeSet j => FppfSetValues (D j) (hD j) N hN
  | .sum I p => ∀ i : I, SheafInputValues (p i)
  | .tensor p q => BilinearSectionValues (linearTypeSheaf E D hD p)
      (linearTypeSheaf E D hD q) N

/-- API for the original sheaf values: the actual linear type represents
its independent values. Free set values use the actual original fppf carrier;
tensor values use the actual local-section bilinear universal property. -/
def sheafInputHomEquiv (p : LinearInputType S J) :
    (linearTypeSheaf E D hD p ⟶ N) ≃ SheafInputValues E D hD N hN p := by
  induction p with
  | scalar => exact Equiv.refl _
  | module s => exact Equiv.refl _
  | freeSet j => exact freeFppfSetModuleHomEquiv (D j) (hD j) N hN
  | sum I p ih =>
      refine (show (∐ (fun i => linearTypeSheaf E D hD (p i)) ⟶ N) ≃
        (∀ i, linearTypeSheaf E D hD (p i) ⟶ N) from
        { toFun := fun f i => Sigma.ι (fun i => linearTypeSheaf E D hD (p i)) i ≫ f
          invFun := Sigma.desc
          left_inv := by intro f; apply Sigma.hom_ext; intro i; simp
          right_inv := by intro f; funext i; simp }).trans (Equiv.piCongrRight ih)
  | tensor p q hp hq => exact tensorModuleOriginalValuesEquiv _ _ N

variable {N' : Scheme.Modules.{u} T} (hN' : IsQuasiCoherentModule N')

/-- Direct postcomposition of original sheaf values: apply the target map
to each original set-label section, linear value and bilinear local value. -/
def SheafInputValues.postcompose (f : N ⟶ N') :
    (p : LinearInputType S J) → SheafInputValues E D hD N hN p →
      SheafInputValues E D hD N' hN' p
  | .scalar, v => v ≫ f
  | .module _, v => v ≫ f
  | .freeSet j, v => FppfSetValues.postcompose (D j) (hD j) N N' hN hN' f v
  | .sum _ p, v => fun i => SheafInputValues.postcompose f (p i) (v i)
  | .tensor _ _, v => BilinearSectionValues.postcompose f v

/-- Naturality of the original input universal property, proved on the
independent values of every syntax constructor. -/
theorem sheafInputHomEquiv_postcompose (p : LinearInputType S J)
    (f : N ⟶ N') (q : linearTypeSheaf E D hD p ⟶ N) :
    sheafInputHomEquiv E D hD N' hN' p (q ≫ f) =
      SheafInputValues.postcompose E D hD N hN hN' f p
        (sheafInputHomEquiv E D hD N hN p q) := by
  induction p with
  | scalar => rfl
  | module s => rfl
  | freeSet j => exact freeFppfSetModuleHomEquiv_postcompose (D j) (hD j) N N' hN hN' f q
  | sum I p ih =>
      funext i
      exact (ih i (Sigma.ι (fun i => linearTypeSheaf E D hD (p i)) i ≫ q)).trans (by rfl)
  | tensor p q hp hq => exact tensorModuleOriginalValuesEquiv_postcompose f _

variable {F : StackGeometry.SchemePF.{u}} {B : PrimitiveStructureOnStack F k}

/-- Definition 6.9: original values that kill the written relation,
expressed before taking the quantity cokernel. -/
abbrev OriginalSheafQuantityValues
    (T : CoGrothendieck F) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (N : T.base.Modules) (hN : IsQuasiCoherentModule N)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature) :=
  {v : SheafInputValues (fun s => (B.moduleCarrier s).module T)
      (B.setCarrier T) hD N hN p.generators //
    B.sheafLinearExpression T hD p.differential ≫
      (sheafInputHomEquiv (fun s => (B.moduleCarrier s).module T)
        (B.setCarrier T) hD N hN p.generators).symm v = 0}

/-- The actual sheaf cokernel represents original independent values that
kill the written relation. This is the missing relation-to-Hom comparison. -/
def originalSheafQuantityHomEquiv
    (T : CoGrothendieck F) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (N : T.base.Modules) (hN : IsQuasiCoherentModule N)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature) :
    (originalQuantityTypeSheaf B p T hD ⟶ N) ≃
      OriginalSheafQuantityValues T hD N hN p := by
  let d := B.sheafLinearExpression T hD p.differential
  let e := sheafInputHomEquiv (fun s => (B.moduleCarrier s).module T)
    (B.setCarrier T) hD N hN p.generators
  refine
    { toFun := fun f => ⟨e (cokernel.π d ≫ f), by
        rw [Equiv.symm_apply_apply, ← Category.assoc, cokernel.condition, zero_comp]⟩
      invFun := fun v => cokernel.desc d (e.symm v.val) v.property
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply (cancel_epi (cokernel.π d)).mp
    simp only [cokernel.π_desc, Equiv.symm_apply_apply]
  · intro v
    apply Subtype.ext
    simp only [cokernel.π_desc, Equiv.apply_symm_apply]

/-- The representing map reads original values by the actual cokernel
projection, retaining the original input rather than only a quotient class. -/
theorem originalSheafQuantityHomEquiv_linearize
    (T : CoGrothendieck F) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (N : T.base.Modules) (hN : IsQuasiCoherentModule N)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature)
    (f : originalQuantityTypeSheaf B p T hD ⟶ N) :
    (sheafInputHomEquiv (fun s => (B.moduleCarrier s).module T)
      (B.setCarrier T) hD N hN p.generators).symm
      (originalSheafQuantityHomEquiv T hD N hN p f).val =
        cokernel.π (B.sheafLinearExpression T hD p.differential) ≫ f :=
  Equiv.symm_apply_apply _ _

/-- Postcompose the original relation-killing values directly, retaining
the original relation equation on inputs before any quantity quotient. -/
def OriginalSheafQuantityValues.postcompose
    (T : CoGrothendieck F) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (N N' : T.base.Modules) (hN : IsQuasiCoherentModule N) (hN' : IsQuasiCoherentModule N')
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature) (f : N ⟶ N')
    (v : OriginalSheafQuantityValues T hD N hN p) :
    OriginalSheafQuantityValues T hD N' hN' p := by
  let e := sheafInputHomEquiv (fun s => (B.moduleCarrier s).module T)
    (B.setCarrier T) hD N hN p.generators
  refine ⟨SheafInputValues.postcompose (fun s => (B.moduleCarrier s).module T)
    (B.setCarrier T) hD N hN hN' f p.generators v.val, ?_⟩
  have he := sheafInputHomEquiv_postcompose (fun s => (B.moduleCarrier s).module T)
    (B.setCarrier T) hD N hN hN' p.generators f (e.symm v.val)
  rw [Equiv.apply_symm_apply] at he
  rw [← he, Equiv.symm_apply_apply, ← Category.assoc, v.property, zero_comp]

/-- Definition 6.9 and Theorem 6.10: postcomposition of constructed quantity
maps is direct postcomposition of the original independent values. -/
theorem originalSheafQuantityHomEquiv_postcompose
    (T : CoGrothendieck F) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (N N' : T.base.Modules) (hN : IsQuasiCoherentModule N) (hN' : IsQuasiCoherentModule N')
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature)
    (f : N ⟶ N') (q : originalQuantityTypeSheaf B p T hD ⟶ N) :
    originalSheafQuantityHomEquiv T hD N' hN' p (q ≫ f) =
      OriginalSheafQuantityValues.postcompose T hD N N' hN hN' p f
        (originalSheafQuantityHomEquiv T hD N hN p q) := by
  apply Subtype.ext
  exact (congrArg
    (sheafInputHomEquiv (fun s => (B.moduleCarrier s).module T)
      (B.setCarrier T) hD N' hN' p.generators) (Category.assoc _ _ _).symm).trans
    (sheafInputHomEquiv_postcompose (fun s => (B.moduleCarrier s).module T)
      (B.setCarrier T) hD N hN hN' p.generators f
        (cokernel.π (B.sheafLinearExpression T hD p.differential) ≫ q))

/-- All original independent quantities, with their declared separate types. -/
abbrev OriginalSheafValues (P : StackQuantityProblem B)
    (T : CoGrothendieck F) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (N : T.base.Modules) (hN : IsQuasiCoherentModule N) :=
  ∀ q, OriginalSheafQuantityValues T hD N hN (P.quantities.type q)

/-- Theorem 6.10: the actual constructed total quantity module represents
the original independent quantity values. In particular this applies to the
structure sheaf on every scheme, with arbitrary small quantity families. -/
def originalQuantityCoproductValuesEquiv (P : StackQuantityProblem B)
    (T : CoGrothendieck F) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (N : T.base.Modules) (hN : IsQuasiCoherentModule N) :
    (originalQuantityCoproduct P T hD ⟶ N) ≃ OriginalSheafValues P T hD N hN :=
  (originalQuantityCoproductHomEquiv P T hD N).trans
    (Equiv.piCongrRight fun q => originalSheafQuantityHomEquiv T hD N hN (P.quantities.type q))

/-- The actual total quantity module has the arbitrary quasi-coherent-value
naturality, acting on every independent original quantity component. -/
theorem originalQuantityCoproductValuesEquiv_postcompose (P : StackQuantityProblem B)
    (T : CoGrothendieck F) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (N N' : T.base.Modules) (hN : IsQuasiCoherentModule N) (hN' : IsQuasiCoherentModule N')
    (f : N ⟶ N') (q : originalQuantityCoproduct P T hD ⟶ N) :
    originalQuantityCoproductValuesEquiv P T hD N' hN' (q ≫ f) =
      fun j => OriginalSheafQuantityValues.postcompose T hD N N' hN hN' (P.quantities.type j) f
        (originalQuantityCoproductValuesEquiv P T hD N hN q j) := by
  funext j
  exact (congrArg
    (originalSheafQuantityHomEquiv T hD N' hN' (P.quantities.type j))
    (Category.assoc _ _ _).symm).trans
      (originalSheafQuantityHomEquiv_postcompose T hD N N' hN hN'
        (P.quantities.type j) f _)

/-- Theorem 6.10 at the actual descended `quantitySheaf`: independent
original values correspond to Hom from the constructed module on every test.
Taking the unit module supplies the asserted original scalar quantities. -/
def quantitySheafValuesEquiv (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)
    (T : CoGrothendieck F) (N : T.base.Modules) (hN : IsQuasiCoherentModule N) :
    ((P.quantitySheaf valid atlas hA).module T ⟶ N) ≃
      OriginalSheafValues P T (atlas.carriers_locallySplit P hA valid.1 T) N hN :=
  originalQuantityCoproductValuesEquiv P T _ N hN

end GlobalValues

end SHIGURE.StackQuantities
