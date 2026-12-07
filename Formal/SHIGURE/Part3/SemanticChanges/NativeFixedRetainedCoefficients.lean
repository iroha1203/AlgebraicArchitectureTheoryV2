import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorCoefficientCoherence

/-! # Coefficients of independent retained shared-fixed models

The original native coefficient square acts on all independent retained fixed
models and maps, with the original shared data and native unit/tower comparisons.
-/

universe u j h
noncomputable section
open CategoryTheory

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
def coefficientTransformation : rows ident U names kept trees R data ⟶
    rows ident U names kept trees S ((fixedDataChange b).obj data) where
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
    change (pullback ident U names kept trees R data f.unop ⋙
        coefficientAt ident U names b data Y.unop) ⋙ Functor.Fiber.fiberInclusion =
      (coefficientAt ident U names b data X.unop ⋙
        pullback ident U names kept trees S ((fixedDataChange b).obj data) f.unop) ⋙
        Functor.Fiber.fiberInclusion
    calc
      _ = (pullback ident U names kept trees R data f.unop ⋙ Functor.Fiber.fiberInclusion) ⋙
          TensorTheory.coefficientChange (U.val Y.unop).selected b := by
        rw [Functor.assoc, coefficientAt_forget, ← Functor.assoc]
      _ = (Functor.Fiber.fiberInclusion ⋙ modelPullback rep R) ⋙
          TensorTheory.coefficientChange (U.val Y.unop).selected b := by rw [pullback_forget]
      _ = Functor.Fiber.fiberInclusion ⋙
          (modelPullback rep R ⋙ TensorTheory.coefficientChange (U.val Y.unop).selected b) := by
        rw [Functor.assoc]
      _ = Functor.Fiber.fiberInclusion ⋙
          (TensorTheory.coefficientChange (U.val X.unop).selected b ⋙ modelPullback rep S) := by
        rw [model_coefficient_square rep b]
      _ = (coefficientAt ident U names b data X.unop ⋙ Functor.Fiber.fiberInclusion) ⋙
          modelPullback rep S := by rw [coefficientAt_forget, Functor.assoc]
      _ = _ := by
        conv_rhs => rw [Functor.assoc, pullback_forget]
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

/-- In any native fixed fiber, equality-transport components read as the original native transport between their actual endpoints. -/
private theorem native_fixed_component_transport {Z : Cat} {C D E : Type*}
    [Category C] [Category D] [Category E] (p : C ⥤ D) (data : D)
    {F G : Z ⟶ Cat.of (p.Fiber data)} {L M : E ⥤ C}
    (eCat : F = G) (native : L = M) (Y : Z) (X : E)
    (left : (F.toFunctor.obj Y).val = L.obj X)
    (right : (G.toFunctor.obj Y).val = M.obj X)
    {P Q : C} (a b : P ⟶ Q)
    (readLeft : HEq a (((Cat.Hom.toNatIso (eqToIso eCat)).hom.app Y).val))
    (readRight : HEq b ((eqToHom native).app X)) : a = b := by
  let fixedPath := congrArg (fun H : Z ⟶ Cat.of (p.Fiber data) => (H.toFunctor.obj Y).val) eCat
  let nativePath := Functor.congr_obj native X
  have fixedRead : HEq (((Cat.Hom.toNatIso (eqToIso eCat)).hom.app Y).val)
      (eqToHom fixedPath) := by
    cases eCat
    rfl
  have nativeRead : HEq ((eqToHom native).app X) (eqToHom nativePath) := by
    cases native
    rfl
  have paths (V W V' W' : C) (q : V = W) (q' : V' = W')
      (hv : V = V') (hw : W = W') : HEq (eqToHom q) (eqToHom q') := by
    cases hv
    cases hw
    have same : q = q' := Subsingleton.elim _ _
    cases same
    rfl
  have middle := paths _ _ _ _ fixedPath nativePath left right
  exact eq_of_heq (readLeft.trans (fixedRead.trans (middle.trans (nativeRead.symm.trans readRight.symm))))

/-- generated fixed χを忘れると、元restricted interpretationのnative coefficient χそのもの。 -/
theorem coefficientChi_native {i l : J} (f : i ⟶ l) (Y : Models ident U names R data l) :
    ((coefficientChi ident U names kept trees b data f).hom.app Y).val =
      (eqToIso (model_coefficient_square
        (restrictedInterpretation (A.rep f) (U.val i) (U.val l) (U.property.1.representative f)) b)).hom.app Y.val := by
  let rep := restrictedInterpretation (A.rep f) (U.val i) (U.val l) (U.property.1.representative f)
  let n := RetainedPointwise.retainedNames (K := sharedPrimitiveTheory (names i)) (names i) (U.val i)
  let targetData := RetainedPointwise.retainedData (K := sharedPrimitiveTheory (names i))
    (names i) (U.val i) S ((fixedDataChange b).obj data)
  let eCat := (coefficientTransformation ident U names kept trees b data).naturality f.op
  let native := model_coefficient_square rep b
  have left :
      ((coefficientAt ident U names b data i).obj
        ((pullback ident U names kept trees R data f).obj Y)).val =
      (TensorTheory.coefficientChange (U.val i).selected b).obj
        ((modelPullback rep R).obj Y.val) :=
    (coefficientAt_object ident U names b data i
      ((pullback ident U names kept trees R data f).obj Y)).trans
        (congrArg (TensorTheory.coefficientChange (U.val i).selected b).obj
          (Functor.congr_obj (pullback_forget ident U names kept trees R data f) Y))
  have right :
      ((pullback ident U names kept trees S ((fixedDataChange b).obj data) f).obj
        ((coefficientAt ident U names b data l).obj Y)).val =
      (modelPullback rep S).obj
        ((TensorTheory.coefficientChange (U.val l).selected b).obj Y.val) :=
    (Functor.congr_obj
      (pullback_forget ident U names kept trees S ((fixedDataChange b).obj data) f)
      ((coefficientAt ident U names b data l).obj Y)).trans
        (congrArg (modelPullback rep S).obj (coefficientAt_object ident U names b data l Y))
  exact native_fixed_component_transport
    (Z := (rows ident U names kept trees R data).obj (op l))
    (C := TensorTheory.Models (U.val i).selected S)
    (E := TensorTheory.Models (U.val l).selected R)
    (p := fixedReduct n S) (data := targetData) eCat native Y Y.val left right
    ((coefficientChi ident U names kept trees b data f).hom.app Y).val
    ((eqToIso native).hom.app Y.val) HEq.rfl HEq.rfl

/-- 実ordinary row輸送のCoGrothendieck像。全独立fixed modelと全native Hを含む。 -/
def totalCoefficientChange : Total ident U names kept trees R data ⥤
    Total ident U names kept trees S ((fixedDataChange b).obj data) :=
  Pseudofunctor.CoGrothendieck.map
    (NativeFixedReduct.ordinaryChange (coefficientTransformation ident U names kept trees b data))

/-- Every actual coefficient image retains its original theory index. -/
theorem total_coefficient_base (X : Total ident U names kept trees R data) :
    ((totalCoefficientChange ident U names kept trees b data).obj X).base = X.base := rfl

/-- The actual coefficient image retains the original whole native model. -/
theorem total_coefficient_object (X : Total ident U names kept trees R data) :
    ((totalCoefficientChange ident U names kept trees b data).obj X).fiber.val =
      (TensorTheory.coefficientChange (U.val X.base).selected b).obj X.fiber.val := rfl

/-- Every coefficient image of an original H retains its original theory arrow. -/
theorem total_coefficient_map_base {X Y : Total ident U names kept trees R data} (H : X ⟶ Y) :
    ((totalCoefficientChange ident U names kept trees b data).map H).base = H.base := rfl

/-- 元の全state Hは、native scalar imageの後に元native χを合成した実射として残る。 -/
theorem total_coefficient_native_state {X Y : Total ident U names kept trees R data} (H : X ⟶ Y) :
    HEq (((totalCoefficientChange ident U names kept trees b data).map H).fiber.val)
      ((TensorTheory.coefficientChange (U.val X.base).selected b).map H.fiber.val ≫
        (eqToIso (model_coefficient_square
          (restrictedInterpretation (A.rep H.base) (U.val X.base) (U.val Y.base)
            (U.property.1.representative H.base)) b)).hom.app Y.fiber.val) := by
  change HEq
    (((coefficientAt ident U names b data X.base).map H.fiber).val ≫
      ((coefficientChi ident U names kept trees b data H.base).hom.app Y.fiber).val) _
  rw [coefficientAt_map, coefficientChi_native]
  rfl

/-- 全endpoint比較とinverseを既change-groupoid functorでそのまま係数輸送する。 -/
def totalCoefficientChanges :
    ChangeGroupoid (Total ident U names kept trees R data) ⥤
      ChangeGroupoid (Total ident U names kept trees S ((fixedDataChange b).obj data)) :=
  mapChanges (totalCoefficientChange ident U names kept trees b data)

/-- Every original endpoint comparison and its inverse are transported by the same whole native functor. -/
theorem total_coefficient_comparison
    {X Y : ChangeGroupoid (Total ident U names kept trees R data)} (c : X ⟶ Y) :
    ((totalCoefficientChanges ident U names kept trees b data).map c).iso =
      (totalCoefficientChange ident U names kept trees b data).mapArrow.mapIso c.iso := rfl

/-- 全nのnative chainと全比較に同じ実係数functorを適用する。 -/
def totalCoefficientNerve (n : ℕ) :
    ChangeNerveGroupoid (Total ident U names kept trees R data) n ⥤
      ChangeNerveGroupoid (Total ident U names kept trees S ((fixedDataChange b).obj data)) n :=
  changeNerveMap (totalCoefficientChange ident U names kept trees b data) n

/-- shared intermediate isoを保持した既Segal自然性を実係数functorへ適用する。 -/
def totalCoefficientSegal (n : ℕ) :
    totalCoefficientNerve ident U names kept trees b data (n + 2) ⋙
        (changeNerveSegalStep (Total ident U names kept trees S ((fixedDataChange b).obj data)) n).functor ≅
      (changeNerveSegalStep (Total ident U names kept trees R data) n).functor ⋙
        changeNervePairMap (totalCoefficientChange ident U names kept trees b data) n :=
  changeNerveSegalStep_naturality (totalCoefficientChange ident U names kept trees b data) n

end Coefficients


end SHIGURE.SemanticChanges.TensorTheory.FixedRetained

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory TensorRealization
universe x
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (U : ChosenContextFamily ident)
  (names : ∀ i, Subsignature K (A.presentation i).signature)

/-- 各iの実共有preimageから元signatureへの既名前包含。 -/
private abbrev preimageNames (i : J) :
    Subsignature (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)).selected.signature K :=
  (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
    (B := A.presentation i) (names i) (names i) (U.val i)).names

/-- 元dataのnative unitそのものを、元のpreimageへ制限した比較。 -/
def dataUnitAt (i : J) (R : CommAlgCat.{u} k) (data : TensorStructure R K) :
    RetainedPointwise.retainedData (K := sharedPrimitiveTheory (names i)) (names i) (U.val i) R
        ((fixedDataChange (𝟙 R)).obj data) ≅
      RetainedPointwise.retainedData (K := sharedPrimitiveTheory (names i)) (names i) (U.val i) R data :=
  (TensorTheory.pullback (Substitution.ofNames (k := R) (preimageNames ident U names i).val)).mapIso
    (fixedDataUnit R data)

/-- 元dataのnative towerそのものを、元のpreimageへ制限した比較。 -/
def dataCompositionAt (i : J) {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T)
    (data : TensorStructure R K) :
    RetainedPointwise.retainedData (K := sharedPrimitiveTheory (names i)) (names i) (U.val i) T
        ((fixedDataChange g).obj ((fixedDataChange f).obj data)) ≅
      RetainedPointwise.retainedData (K := sharedPrimitiveTheory (names i)) (names i) (U.val i) T
        ((fixedDataChange (f ≫ g)).obj data) :=
  (TensorTheory.pullback (Substitution.ofNames (k := T) (preimageNames ident U names i).val)).mapIso
    (fixedDataComposition f g data)

/-- 任意restricted fixed modelの元native unitは、元dataを制限したunitとwhole reductで可換する。 -/
theorem coefficientAt_native_unit_square (i : J) (R : CommAlgCat.{u} k) (data : TensorStructure R K)
    (X : Models ident U names R data i) :
    (fixedReduct (P := (U.val i).selected)
      (RetainedPointwise.retainedNames (K := sharedPrimitiveTheory (names i)) (names i) (U.val i)) R).map
        ((modelScalarUnit (U.val i).selected R).hom.app X.val) ≫ eqToHom X.property =
      eqToHom (((coefficientAt ident U names (𝟙 R) data i).obj X).property) ≫
        (dataUnitAt ident U names i R data).hom := by
  let F := sharedPrimitiveTheory (names i)
  let m := preimageNames ident U names i
  let n := RetainedPointwise.retainedNames (K := F) (names i) (U.val i)
  let d := RetainedPointwise.retainedData (K := F) (names i) (U.val i) R data
  let q := TensorTheory.pullback (Substitution.ofNames (k := R) m.val)
  let freeModel : TensorTheory.Models F R := ⟨data, fun l => nomatch l⟩
  let freeFixed : FixedModels (P := F) m R d := ⟨freeModel, rfl⟩
  have coreSquare := fixed_coefficient_unit_reduct_square (P := (U.val i).selected) n R d X
  have freeSquare := fixed_coefficient_unit_reduct_square (P := F) m R d freeFixed
  simp only [eqToHom_refl, Category.comp_id] at freeSquare
  change q.map (fixedDataUnit R data).hom =
    eqToHom (((fixedCoefficientChange (P := F) m (𝟙 R) d).obj freeFixed).property) ≫
      (fixedDataUnit R d).hom at freeSquare
  change (fixedReduct (P := (U.val i).selected) n R).map
      ((modelScalarUnit (U.val i).selected R).hom.app X.val) ≫ eqToHom X.property =
    eqToHom (((coefficientAt ident U names (𝟙 R) data i).obj X).property) ≫
      q.map (fixedDataUnit R data).hom
  rw [coreSquare, freeSquare]
  simp only [← Category.assoc, eqToHom_trans]

/-- iterated/direct両fixed propertyを持つ元native towerの全還元平方。 -/
theorem coefficientAt_native_tower_square (i : J)
    {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T)
    (data : TensorStructure R K) (X : Models ident U names R data i) :
    let Xf := (coefficientAt ident U names f data i).obj X
    let Xfg := (coefficientAt ident U names g ((fixedDataChange f).obj data) i).obj Xf
    let Xdirect := (coefficientAt ident U names (f ≫ g) data i).obj X
    (fixedReduct (P := (U.val i).selected)
      (RetainedPointwise.retainedNames (K := sharedPrimitiveTheory (names i)) (names i) (U.val i)) T).map
        ((modelScalarTower (U.val i).selected f g).hom.app X.val) ≫ eqToHom Xdirect.property =
      eqToHom Xfg.property ≫ (dataCompositionAt ident U names i f g data).hom := by
  let F := sharedPrimitiveTheory (names i)
  let m := preimageNames ident U names i
  let n := RetainedPointwise.retainedNames (K := F) (names i) (U.val i)
  let d := RetainedPointwise.retainedData (K := F) (names i) (U.val i) R data
  let qT := TensorTheory.pullback (Substitution.ofNames (k := T) m.val)
  let freeModel : TensorTheory.Models F R := ⟨data, fun l => nomatch l⟩
  let freeFixed : FixedModels (P := F) m R d := ⟨freeModel, rfl⟩
  let freeF := (fixedCoefficientChange (P := F) m f d).obj freeFixed
  let freeIterated := (fixedCoefficientChange (P := F) m g ((fixedDataChange f).obj d)).obj freeF
  let freeDirect := (fixedCoefficientChange (P := F) m (f ≫ g) d).obj freeFixed
  let coreF := (fixedCoefficientChange (P := (U.val i).selected) n f d).obj X
  let coreIterated := (fixedCoefficientChange (P := (U.val i).selected) n g
    ((fixedDataChange f).obj d)).obj coreF
  let coreDirect := (fixedCoefficientChange (P := (U.val i).selected) n (f ≫ g) d).obj X
  let Xf := (coefficientAt ident U names f data i).obj X
  let Xfg := (coefficientAt ident U names g ((fixedDataChange f).obj data) i).obj Xf
  let Xdirect := (coefficientAt ident U names (f ≫ g) data i).obj X
  have coreSquare := fixed_coefficient_tower_reduct_square (P := (U.val i).selected) n f g d X
  change (fixedReduct (P := (U.val i).selected) n T).map
      ((modelScalarTower (U.val i).selected f g).hom.app X.val) ≫ eqToHom coreDirect.property =
    eqToHom coreIterated.property ≫ (fixedDataComposition f g d).hom at coreSquare
  have freeSquare := fixed_coefficient_tower_reduct_square (P := F) m f g d freeFixed
  change qT.map (fixedDataComposition f g data).hom ≫ eqToHom freeDirect.property =
    eqToHom freeIterated.property ≫ (fixedDataComposition f g d).hom at freeSquare
  change (fixedReduct (P := (U.val i).selected) n T).map
      ((modelScalarTower (U.val i).selected f g).hom.app X.val) ≫ eqToHom Xdirect.property =
    eqToHom Xfg.property ≫ qT.map (fixedDataComposition f g data).hom
  apply (cancel_mono (eqToHom freeDirect.property)).1
  calc
    _ = (fixedReduct (P := (U.val i).selected) n T).map
        ((modelScalarTower (U.val i).selected f g).hom.app X.val) ≫
          eqToHom coreDirect.property := by
      simp only [Category.assoc, eqToHom_trans]
    _ = eqToHom coreIterated.property ≫ (fixedDataComposition f g d).hom := coreSquare
    _ = _ := by
      rw [Category.assoc, freeSquare]
      simp only [← Category.assoc, eqToHom_trans]


end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
