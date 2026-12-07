import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorCoefficientCoherence

/-! # Coefficients of independent retained shared-fixed models

The original native coefficient square acts on all independent retained fixed
models and maps, with the original shared data and native unit/tower comparisons.
-/

universe u j h
noncomputable section
open CategoryTheory

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory Opposite
universe bW hW uW vW cW wW

/-- Equality of two arbitrary whole functors into one CoGrothendieck category
identifies their entire dependent native state maps heterogeneously. This avoids
introducing endpoint equality transports into a concrete model-valued goal. -/
private theorem totalFunctorEq_fiberHEq
    {I : Type bW} [Category.{hW} I]
    (P : TheorySemantics.{bW,hW,uW,vW} I)
    {C : Type cW} [Category.{wW} C]
    {F G : C ⥤ TotalCategory P} (e : F = G)
    {A B : C} (H : A ⟶ B) : HEq (F.map H).fiber (G.map H).fiber := by
  cases e
  rfl

/-- The original cartesian whole arrow is constructed once from its owning
ordinary row map, without replacing that map by a separately written pullback. -/
private def ordinaryCartesianMap
    {I : Type bW} [Category.{hW} I] (F : Iᵒᵖ ⥤ Cat.{vW,uW})
    {i l : I} (f : i ⟶ l) (Y : F.obj (op l)) :
    Pseudofunctor.CoGrothendieck.Hom
      (F := F.toPseudoFunctor')
      (⟨i, (F.map f.op).toFunctor.obj Y⟩ : TotalCategory F.toPseudoFunctor')
      (⟨l, Y⟩ : TotalCategory F.toPseudoFunctor') :=
  ⟨f, 𝟙 ((F.map f.op).toFunctor.obj Y)⟩

/-- The image of the original base-f/identity-state edge is exactly the
component of ordinary naturality. The original native state is read first;
map_id and id_comp are used as local equality values, never as goal-wide rewrites. -/
private theorem ordinaryCartesianMap_fiber
    {I : Type bW} [Category.{hW} I] {F G : Iᵒᵖ ⥤ Cat.{vW,uW}}
    (α : F ⟶ G) {i l : I} (f : i ⟶ l) (Y : F.obj (op l)) :
    ((Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map
      (ordinaryCartesianMap F f Y)).fiber =
      eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor (α.naturality f.op)) Y) := by
  have identityValue :
      (α.app (op i)).toFunctor.map (𝟙 ((F.map f.op).toFunctor.obj Y)) =
        𝟙 ((α.app (op i)).toFunctor.obj ((F.map f.op).toFunctor.obj Y)) :=
    (α.app (op i)).toFunctor.map_id _
  calc
    _ = (α.app (op i)).toFunctor.map (𝟙 ((F.map f.op).toFunctor.obj Y)) ≫
        eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor (α.naturality f.op)) Y) :=
      ordinaryTotalMap_fiber α
        (ordinaryCartesianMap F f Y)
    _ = (𝟙 ((α.app (op i)).toFunctor.obj ((F.map f.op).toFunctor.obj Y))) ≫
        eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor (α.naturality f.op)) Y) :=
      congrArg
        (fun state : (α.app (op i)).toFunctor.obj ((F.map f.op).toFunctor.obj Y) ⟶
            (α.app (op i)).toFunctor.obj ((F.map f.op).toFunctor.obj Y) =>
          state ≫ eqToHom (Functor.congr_obj
            (congrArg Cat.Hom.toFunctor (α.naturality f.op)) Y)) identityValue
    _ = _ := Category.id_comp _

/-- The ordinary image of a cartesian edge recovers its generated interchange cell before any native model is substituted. -/
private theorem ordinaryCartesianMap_cell
    {I : Type bW} [Category.{hW} I] {F G : Iᵒᵖ ⥤ Cat.{vW,uW}}
    (α : F ⟶ G) {i l : I} (f : i ⟶ l) (Y : F.obj (op l)) :
    ((Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map
      (ordinaryCartesianMap F f Y)).fiber =
      (Cat.Hom.toNatIso (eqToIso (α.naturality f.op))).hom.app Y := by
  change _ = (eqToHom (α.naturality f.op)).toNatTrans.app Y
  exact (ordinaryCartesianMap_fiber α f Y).trans
    (Cat.eqToHom_app _ _ (α.naturality f.op) Y).symm

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory
open CategoryTheory Opposite
variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]

/-- For an arbitrary original native total arrow, a state consisting only of its
endpoint equality transport is sent to the original coefficient interchange.
The native total objects and arrow remain variables throughout this calculation. -/
private theorem mixed_coefficient_transport_state
    (E : J ⥤ Presentation k) {R S : CommAlgCat.{u} k} (b : R ⟶ S)
    {X Y : TotalCategory (mixedSemantics E R)} (H : X ⟶ Y)
    (e : X.fiber = ((mixedCoefficientFamily E).theoryPullback R H.base).obj Y.fiber)
    (erased : H.fiber = eqToHom e) :
    HEq ((mixedTotalCoefficientChange E b).map H).fiber
      (((mixedCoefficientFamily E).interchange b H.base).hom.app Y.fiber) := by
  let C := mixedCoefficientFamily E
  have scalarRead : (C.coefficientChange b X.base).map H.fiber =
      eqToHom (congrArg (C.coefficientChange b X.base).obj e) :=
    (congrArg (C.coefficientChange b X.base).map erased).trans
      (eqToHom_map (C.coefficientChange b X.base) e)
  have state := mixedTotalCoefficientChange_state E b H
  exact state.trans ((heq_of_eq (congrArg
    (fun h => h ≫ (C.interchange b H.base).hom.app Y.fiber) scalarRead)).trans
      (eqToHom_comp_heq ((C.interchange b H.base).hom.app Y.fiber)
        (congrArg (C.coefficientChange b X.base).obj e)))

end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TensorTheory
open CategoryTheory
variable {k : Type u} [CommRing k]

/-- Equality of whole native model functor isomorphisms identifies their native
components heterogeneously before a stored Cat carrier is substituted. -/
private theorem native_model_iso_component_heq
    (P Q : Presentation k) (R S : CommAlgCat.{u} k)
    (F G : Models P R ⥤ Models Q S) (η θ : F ≅ G) (e : η = θ)
    (X : Models P R) : HEq (η.hom.app X) (θ.hom.app X) :=
  heq_of_eq (congrArg (fun χ : F ≅ G => χ.hom.app X) e)

end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory
universe nativeCarrier nativeHom

/-- Explicit equality of a stored row category with the native category reads
any original whole state in that native category before further specialization. -/
private theorem native_row_state_heq
    (N : Type nativeCarrier) [Category.{nativeHom} N]
    (D : Cat.{nativeHom,nativeCarrier}) (e : D = Cat.of N)
    {X Y : D} (state : X ⟶ Y) :
    HEq state ((eqToHom e).toFunctor.map state) := by
  cases e
  rfl

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise
open CategoryTheory TensorRealization
variable {k : Type u} [CommRing k] {K P : Presentation k}

/-- 任意の元共有データをpreimageへ制限してから係数変更しても、逆順と一致する。 -/
theorem retained_data_coefficient
    (n : Subsignature K.signature P.signature) (U : Context P)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : TensorStructure R K.signature) :
    (fixedDataChange b).obj (retainedData (K := K) n U R data) =
      retainedData (K := K) n U S ((fixedDataChange b).obj data) := by
  letI := b.hom.toRingHom.toAlgebra
  let m := (rawSharedContext (K := K) (B := P) n n U).names
  have square := TensorTheory.coefficient_square (k := R) (R := S)
    (Substitution.ofNames (k := R) m.val)
  rw [mapScalars_names] at square
  exact Functor.congr_obj square data

end SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe x
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (U : ChosenContextFamily ident)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i)) (B := A.presentation i)
      (names i) (names i) (U.val i)) (U.val l))

section Coefficients
variable {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : TensorStructure R K)

/-- derived data等式と既native coefficient squareから、各実fixed fiberの係数輸送を生成する。 -/
def coefficientAt (i : J) : Models ident U names R data i ⥤
    Models ident U names S ((fixedDataChange b).obj data) i := by
  let n := RetainedPointwise.retainedNames (K := sharedPrimitiveTheory (names i)) (names i) (U.val i)
  let dR := RetainedPointwise.retainedData (K := sharedPrimitiveTheory (names i))
    (names i) (U.val i) R data
  let M := fixedDataChange (K := (RetainedPointwise.rawSharedContext
    (K := sharedPrimitiveTheory (names i)) (B := A.presentation i)
    (names i) (names i) (U.val i)).selected.signature) b
  exact Functor.Fiber.inducedFunctor
    (F := Functor.Fiber.fiberInclusion ⋙ TensorTheory.coefficientChange (U.val i).selected b) (by
      change Functor.Fiber.fiberInclusion ⋙
          (TensorTheory.coefficientChange (U.val i).selected b ⋙ fixedReduct n S) = _
      rw [← fixedCoefficientSquare n b, ← Functor.assoc,
        Functor.Fiber.fiberInclusion_comp_eq_const]
      have constantSquare :
          (Functor.const (Models ident U names R data i)).obj dR ⋙ M =
            (Functor.const (Models ident U names R data i)).obj (M.obj dR) :=
        Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (M.map_id dR))
      exact constantSquare.trans
        (congrArg ((Functor.const (Models ident U names R data i)).obj)
          (RetainedPointwise.retained_data_coefficient (K := sharedPrimitiveTheory (names i))
            (names i) (U.val i) b data)))

/-- 係数輸送後の全native modelは元の実coefficientChange像。 -/
theorem coefficientAt_object (i : J) (X : Models ident U names R data i) :
    ((coefficientAt ident U names b data i).obj X).val =
      (TensorTheory.coefficientChange (U.val i).selected b).obj X.val := rfl

/-- 可逆とは限らない全native Hが元のcoefficientChange.mapのまま残る。 -/
theorem coefficientAt_map (i : J) {X Y : Models ident U names R data i} (H : X ⟶ Y) :
    ((coefficientAt ident U names b data i).map H).val =
      (TensorTheory.coefficientChange (U.val i).selected b).map H.val := rfl

/-- forgetはgenerated fixednessだけを除き、全native係数輸送をそのまま読む。 -/
theorem coefficientAt_forget (i : J) :
    coefficientAt ident U names b data i ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ TensorTheory.coefficientChange (U.val i).selected b := rfl

/-- raw由来のtheory pullbackと実native係数平方から、全Jのordinary NatTransを生成する。 -/
def coefficientTransformation : rows ident U names (@kept) (@trees) R data ⟶
    rows ident U names (@kept) (@trees) S ((fixedDataChange b).obj data) where
  app X := (coefficientAt ident U names b data X.unop).toCatHom
  naturality {X Y} f := by
    apply Cat.ext
    apply RetainedPointwise.fixed_native_functor_eq
      (RetainedPointwise.retainedNames (K := sharedPrimitiveTheory (names Y.unop))
        (names Y.unop) (U.val Y.unop)) S
      (RetainedPointwise.retainedData (K := sharedPrimitiveTheory (names Y.unop))
        (names Y.unop) (U.val Y.unop) S ((fixedDataChange b).obj data))
    let rep := restrictedInterpretation (A.rep f.unop) (U.val Y.unop) (U.val X.unop)
      (U.property.1.representative f.unop)
    change (pullback ident U names (@kept) (@trees) R data f.unop ⋙
        coefficientAt ident U names b data Y.unop) ⋙ Functor.Fiber.fiberInclusion =
      (coefficientAt ident U names b data X.unop ⋙
        pullback ident U names (@kept) (@trees) S ((fixedDataChange b).obj data) f.unop) ⋙
        Functor.Fiber.fiberInclusion
    calc
      _ = (pullback ident U names (@kept) (@trees) R data f.unop ⋙ Functor.Fiber.fiberInclusion) ⋙
          TensorTheory.coefficientChange (U.val Y.unop).selected b := by
        rw [Functor.assoc, coefficientAt_forget, ← Functor.assoc]
      _ = (Functor.Fiber.fiberInclusion ⋙ modelPullback rep R) ⋙
          TensorTheory.coefficientChange (U.val Y.unop).selected b := by rw [pullback_forget ident U names (@kept) (@trees) R data f.unop]
      _ = Functor.Fiber.fiberInclusion ⋙
          (modelPullback rep R ⋙ TensorTheory.coefficientChange (U.val Y.unop).selected b) := by
        rw [Functor.assoc]
      _ = Functor.Fiber.fiberInclusion ⋙
          (TensorTheory.coefficientChange (U.val X.unop).selected b ⋙ modelPullback rep S) := by
        rw [model_coefficient_square rep b]
      _ = (coefficientAt ident U names b data X.unop ⋙ Functor.Fiber.fiberInclusion) ⋙
          modelPullback rep S := by rw [coefficientAt_forget, Functor.assoc]
      _ = _ := by
        conv_rhs => rw [Functor.assoc,
          pullback_forget ident U names (@kept) (@trees) S ((fixedDataChange b).obj data) f.unop]
        rfl

/-- 全native coefficient平方から生成された実fixed-row interchange。 -/
def coefficientChi {i l : J} (f : i ⟶ l) :
    pullback ident U names kept trees R data f ⋙ coefficientAt ident U names b data i ≅
      coefficientAt ident U names b data l ⋙
        pullback ident U names kept trees S ((fixedDataChange b).obj data) f :=
  Cat.Hom.toNatIso (eqToIso ((coefficientTransformation ident U names kept trees b data).naturality f.op))

/-- 任意の元native Hに対して、generated χは実naturality squareを満たす。 -/
theorem coefficientChi_allH {i l : J} (f : i ⟶ l)
    {X Y : Models ident U names R data l} (H : X ⟶ Y) :
    (pullback ident U names kept trees R data f ⋙ coefficientAt ident U names b data i).map H ≫
        (coefficientChi ident U names kept trees b data f).hom.app Y =
      (coefficientChi ident U names kept trees b data f).hom.app X ≫
        (coefficientAt ident U names b data l ⋙
          pullback ident U names kept trees S ((fixedDataChange b).obj data) f).map H :=
  (coefficientChi ident U names kept trees b data f).hom.naturality H

/-- 実ordinary row輸送のCoGrothendieck像。全独立fixed modelと全native Hを含む。 -/
def totalCoefficientChange : Total ident U names (@kept) (@trees) R data ⥤
    Total ident U names (@kept) (@trees) S ((fixedDataChange b).obj data) :=
  Pseudofunctor.CoGrothendieck.map
    (NativeFixedReduct.ordinaryChange (coefficientTransformation ident U names (@kept) (@trees) b data))

/-- The actual full retained coefficient map forgets to the original ambient total coefficient map on all independent objects and native H. -/
theorem total_coefficient_forget :
    totalCoefficientChange ident U names (@kept) (@trees) b data ⋙
        forgetTotal ident U names (@kept) (@trees) S ((fixedDataChange b).obj data) =
      forgetTotal ident U names (@kept) (@trees) R data ⋙
        mixedTotalCoefficientChange (restrictedTheoryFunctor ident U) b := by
  let E' := restrictedTheoryFunctor ident U
  let α := coefficientTransformation ident U names (@kept) (@trees) b data
  let ρR := forgetTransformation ident U names (@kept) (@trees) R data
  let ρS := forgetTransformation ident U names (@kept) (@trees) S ((fixedDataChange b).obj data)
  let β : chosenModels ident U R ⟶ chosenModels ident U S := {
    app X := (TensorTheory.coefficientChange (U.val X.unop).selected b).toCatHom
    naturality {X Y} f := (tensorRows k).square b (E'.op.map f) }
  have strongβ : NativeFixedReduct.ordinaryChange β = (mixedCoefficientFamily E').map b.toLoc := rfl
  have rowSquare : α ≫ ρS = ρR ≫ β := by
    apply NatTrans.ext
    funext X
    apply Cat.ext
    exact coefficientAt_forget ident U names b data X.unop
  change Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange α) ⋙
      Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange ρS) =
    Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange ρR) ⋙
      Pseudofunctor.CoGrothendieck.map ((mixedCoefficientFamily E').map b.toLoc)
  rw [← strongβ]
  calc
    _ = Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange (α ≫ ρS)) := by
      rw [NativeFixedReduct.ordinary_change_comp, Pseudofunctor.CoGrothendieck.map_comp_eq]
    _ = Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange (ρR ≫ β)) := by rw [rowSquare]
    _ = _ := by
      rw [NativeFixedReduct.ordinary_change_comp, Pseudofunctor.CoGrothendieck.map_comp_eq]

/-- The whole native forgetting square reads every original independent total H before selecting any particular primitive or context model. -/
theorem total_coefficient_forget_state
    {X Y : Total ident U names (@kept) (@trees) R data} (H : X ⟶ Y) :
    HEq
      (((forgetTotal ident U names (@kept) (@trees) S ((fixedDataChange b).obj data)).map
        ((totalCoefficientChange ident U names (@kept) (@trees) b data).map H)).fiber)
      (((mixedTotalCoefficientChange (restrictedTheoryFunctor ident U) b).map
        ((forgetTotal ident U names (@kept) (@trees) R data).map H)).fiber) :=
  NativeFixedReduct.totalFunctorEq_fiberHEq (chosenModels ident U S).toPseudoFunctor'
    (total_coefficient_forget ident U names (@kept) (@trees) b data) H

/-- The original whole coefficient image of the owning row's cartesian arrow
is shared verbatim by the generated cell and native forgetting readouts. -/
private def mappedCartesianMap {i l : J} (f : i ⟶ l)
    (Y : Models ident U names R data l) :=
  (totalCoefficientChange ident U names (@kept) (@trees) b data).map
    (NativeFixedReduct.ordinaryCartesianMap
      (rows ident U names (@kept) (@trees) R data) f Y)

/-- The generated fixed cell is read from the same shared whole coefficient
image used by native forgetting, with the original owning-row naturality. -/
private theorem actual_cartesian_cell_readout {i l : J} (f : i ⟶ l)
    (Y : Models ident U names R data l) :
    (mappedCartesianMap ident U names (@kept) (@trees) b data f Y).fiber =
      (Cat.Hom.toNatIso (eqToIso
        ((coefficientTransformation ident U names (@kept) (@trees) b data).naturality f.op))).hom.app Y :=
  NativeFixedReduct.ordinaryCartesianMap_cell
    (coefficientTransformation ident U names (@kept) (@trees) b data) f Y

/-- Native forgetting retains every original state H up to its canonical endpoint equality transport. -/
private theorem native_forget_state_heq
    {X Y : Total ident U names (@kept) (@trees) R data} (H : X ⟶ Y) :
    HEq (((forgetTotal ident U names (@kept) (@trees) R data).map H).fiber) H.fiber.val := by
  have read := NativeFixedReduct.ordinaryTotalMap_fiber
    (forgetTransformation ident U names (@kept) (@trees) R data) H
  exact (heq_of_eq read).trans (comp_eqToHom_heq _ _)

/-- Forgetting the owning row's same cartesian arrow reads exactly the
component of the original whole-row forgetting naturality. -/
private theorem native_forget_cartesian_state {i l : J} (f : i ⟶ l)
    (Y : Models ident U names R data l) :
    ((forgetTotal ident U names (@kept) (@trees) R data).map
      (NativeFixedReduct.ordinaryCartesianMap
      (rows ident U names (@kept) (@trees) R data) f Y)).fiber =
      eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor
      ((forgetTransformation ident U names (@kept) (@trees) R data).naturality f.op)) Y) :=
  NativeFixedReduct.ordinaryCartesianMap_fiber
    (forgetTransformation ident U names (@kept) (@trees) R data) f Y

/-- The actual native scalar state uses the same owning-row cartesian
arrow as the whole forgetting square and retains the existing native interchange. -/
private theorem native_scalar_after_forget_cartesian {i l : J} (f : i ⟶ l)
    (Y : Models ident U names R data l) :
    ((fun {p : Prop} (_ : p) => p)
      (mixed_coefficient_transport_state (restrictedTheoryFunctor ident U) b
      ((forgetTotal ident U names (@kept) (@trees) R data).map
        (NativeFixedReduct.ordinaryCartesianMap
      (rows ident U names (@kept) (@trees) R data) f Y))
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor
      ((forgetTransformation ident U names (@kept) (@trees) R data).naturality f.op)) Y)
      (native_forget_cartesian_state ident U names (@kept) (@trees) data f Y))) :=
  mixed_coefficient_transport_state (restrictedTheoryFunctor ident U) b
      ((forgetTotal ident U names (@kept) (@trees) R data).map
        (NativeFixedReduct.ordinaryCartesianMap
      (rows ident U names (@kept) (@trees) R data) f Y))
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor
      ((forgetTransformation ident U names (@kept) (@trees) R data).naturality f.op)) Y)
      (native_forget_cartesian_state ident U names (@kept) (@trees) data f Y)

/-- Diagnostic only: isolate the exact actual nativeRead application before
combining it with the original all-H state equation. No public conclusion is asserted. -/
theorem diagnostic_native_read_application {i l : J} (f : i ⟶ l)
    (Y : Models ident U names R data l) :
    ((fun {p : Prop} (_ : p) => p)
      (let rep := restrictedInterpretation (A.rep f) (U.val i) (U.val l)
        (U.property.1.representative f);
      native_model_iso_component_heq (U.val l).selected (U.val i).selected R S
        (modelPullback rep R ⋙ TensorTheory.coefficientChange (U.val i).selected b)
        (TensorTheory.coefficientChange (U.val l).selected b ⋙ modelPullback rep S)
        ((chosenFullCoefficientFamily ident U).interchange b f)
        (chosenRepresentativeChi ident f U b)
        (chosenFullCoefficientFamily_interchange ident U b f) Y.val)) :=
  let rep := restrictedInterpretation (A.rep f) (U.val i) (U.val l)
        (U.property.1.representative f);
      native_model_iso_component_heq (U.val l).selected (U.val i).selected R S
        (modelPullback rep R ⋙ TensorTheory.coefficientChange (U.val i).selected b)
        (TensorTheory.coefficientChange (U.val l).selected b ⋙ modelPullback rep S)
        ((chosenFullCoefficientFamily ident U).interchange b f)
        (chosenRepresentativeChi ident f U b)
        (chosenFullCoefficientFamily_interchange ident U b f) Y.val

/-- Diagnostic only: consume the actual fiber-category equality on the original native interchange state. -/
private theorem diagnostic_explicit_row_native_state {i l : J} (f : i ⟶ l) (Y : Models ident U names R data l) :
    ((fun {p : Prop} (_ : p) => p)
      (NativeFixedReduct.native_row_state_heq (TensorTheory.Models (U.val i).selected S)
      ((chosenFullCoefficientFamily ident U).fiber S i)
      (chosenFullCoefficientFamily_fiber ident U S i)
      (((chosenFullCoefficientFamily ident U).interchange b f).hom.app Y.val))) :=
  NativeFixedReduct.native_row_state_heq (TensorTheory.Models (U.val i).selected S)
      ((chosenFullCoefficientFamily ident U).fiber S i)
      (chosenFullCoefficientFamily_fiber ident U S i)
      (((chosenFullCoefficientFamily ident U).interchange b f).hom.app Y.val)

/-- Diagnostic only: the first native cell connection uses the very same
whole mapped cartesian arrow on both sides of its single transitivity step. -/
private theorem diagnostic_shared_cartesian_forget {i l : J} (f : i ⟶ l)
    (Y : Models ident U names R data l) :
    HEq (((Cat.Hom.toNatIso (eqToIso
        ((coefficientTransformation ident U names (@kept) (@trees) b data).naturality f.op))).hom.app Y).val) (((forgetTotal ident U names (@kept) (@trees) S ((fixedDataChange b).obj data)).map (mappedCartesianMap ident U names (@kept) (@trees) b data f Y)).fiber) :=
  @HEq.trans _ _ _
    (((Cat.Hom.toNatIso (eqToIso
        ((coefficientTransformation ident U names (@kept) (@trees) b data).naturality f.op))).hom.app Y).val)
    ((mappedCartesianMap ident U names (@kept) (@trees) b data f Y).fiber.val)
    (((forgetTotal ident U names (@kept) (@trees) S ((fixedDataChange b).obj data)).map (mappedCartesianMap ident U names (@kept) (@trees) b data f Y)).fiber)
    ((heq_of_eq (congrArg Subtype.val
      (actual_cartesian_cell_readout ident U names (@kept) (@trees) b data f Y))).symm)
    ((native_forget_state_heq ident U names (@kept) (@trees) ((fixedDataChange b).obj data) (mappedCartesianMap ident U names (@kept) (@trees) b data f Y)).symm)

/-- The accepted shared cartesian cell-forget readout is joined to the all-original-H whole coefficient square. -/
private theorem shared_cartesian_whole_state {i l : J} (f : i ⟶ l) (Y : Models ident U names R data l) :
    ((fun {p : Prop} (_ : p) => p)
      ((diagnostic_shared_cartesian_forget ident U names (@kept) (@trees) b data f Y).trans
      (total_coefficient_forget_state ident U names (@kept) (@trees) b data (NativeFixedReduct.ordinaryCartesianMap
        (rows ident U names (@kept) (@trees) R data) f Y)))) :=
  (diagnostic_shared_cartesian_forget ident U names (@kept) (@trees) b data f Y).trans
      (total_coefficient_forget_state ident U names (@kept) (@trees) b data (NativeFixedReduct.ordinaryCartesianMap
        (rows ident U names (@kept) (@trees) R data) f Y))

/-- The same owning cartesian whole state is joined to its checked native scalar image. -/
theorem shared_cartesian_scalar_state {i l : J} (f : i ⟶ l) (Y : Models ident U names R data l) :
    ((fun {p : Prop} (_ : p) => p)
      ((shared_cartesian_whole_state (ident := ident) (U := U) (names := names) (kept := @kept) (trees := @trees) (b := b) (data := data) f Y).trans
      (native_scalar_after_forget_cartesian ident U names (@kept) (@trees) b data f Y))) :=
  (shared_cartesian_whole_state (ident := ident) (U := U) (names := names) (kept := @kept) (trees := @trees) (b := b) (data := data) f Y).trans
      (native_scalar_after_forget_cartesian ident U names (@kept) (@trees) b data f Y)

end Coefficients
end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
