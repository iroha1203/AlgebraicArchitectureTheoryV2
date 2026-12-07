import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedSpecifiedCoefficientCoherence

/-! # Native coefficients of independent specified retained fixed models

Original admissible shared data generate their actual native scalar images and
all retained preimage data. The coefficient functor acts on every independent
retained model and map, and its native unit/tower comparisons retain both data
endpoints without identifying their distinct fixed fibers.
-/

universe u j h
noncomputable section
open CategoryTheory



namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization
universe x
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)

/-- 空Law shared presentationの実model。元dataのnative admissionだけを使用する。 -/
private def nativeDataModel (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) :
    Specified.Models (RawShared.presentation (k := k) K) R :=
  ⟨data.obj, ⟨data.property, fun l => nomatch l⟩⟩

/-- 元whole dataを共有preimageへ実制限したadmissible data object。 -/
private def localDataAt (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) (i : J) :
    AdmissibleDiagrams R
      (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).selected.signature :=
  (admissibleFixedReduct (P := RawShared.presentation (k := k) K)
    (RetainedPointwise.Specified.sharedNames (K := RawShared.presentation (k := k) K)
      (names i) (U.val i)) R).obj (nativeDataModel R data)

/-- 局所admissible dataの元diagramは、元whole dataの実名前制限そのもの。 -/
private theorem localDataAt_object (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) (i : J) :
    (localDataAt A U names R data i).obj =
      RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
        (names i) (U.val i) R data.obj := rfl

/-- 元whole dataのactual scalar imageと共有preimage制限のnative互換性を実生成する。 -/
private theorem localDataAt_coefficient {R S : CommAlgCat.{u} k} (b : R ⟶ S)
    (data : AdmissibleDiagrams R K) (i : J) :
    (admissibleDataChange b).obj (localDataAt A U names R data i) =
      localDataAt A U names S ((admissibleDataChange b).obj data) i := by
  let m := RetainedPointwise.Specified.sharedNames (K := RawShared.presentation (k := k) K)
    (names i) (U.val i)
  have square := Functor.congr_obj
    (admissibleFixedCoefficientSquare (P := RawShared.presentation (k := k) K) m b)
    (nativeDataModel R data)
  have nativeImage :
      (Specified.coefficientChange (RawShared.presentation (k := k) K) b).obj (nativeDataModel R data) =
        nativeDataModel S ((admissibleDataChange b).obj data) :=
    ObjectProperty.FullSubcategory.ext rfl
  exact square.trans (congrArg (admissibleFixedReduct (P := RawShared.presentation (k := k) K) m S).obj nativeImage)

section Coefficients
variable (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
  {S : CommAlgCat.{u} k} (b : R ⟶ S)

/-- 全independent restricted modelの係数像を、実global scalar-image dataのfiberへ入れる。 -/
def nativeCoefficientAt (i : J) : Models A U names R data.obj i ⥤
    Models A U names S ((admissibleDataChange b).obj data).obj i := by
  let n := RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
    (names i) (U.val i)
  let dR := localDataAt A U names R data i
  let dS := localDataAt A U names S ((admissibleDataChange b).obj data) i
  let M := admissibleDataChange
    (K := (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).selected.signature) b
  let middle : AdmissibleFixedModels (P := (U.val i).selected) n R dR ⥤
      AdmissibleFixedModels (P := (U.val i).selected) n S dS := by
    exact Functor.Fiber.inducedFunctor
      (F := Functor.Fiber.fiberInclusion ⋙ Specified.coefficientChange (U.val i).selected b) (by
        change Functor.Fiber.fiberInclusion ⋙
          (Specified.coefficientChange (U.val i).selected b ⋙ admissibleFixedReduct n S) = _
        rw [← admissibleFixedCoefficientSquare n b, ← Functor.assoc,
          Functor.Fiber.fiberInclusion_comp_eq_const]
        have constSquare :
            (Functor.const (AdmissibleFixedModels (P := (U.val i).selected) n R dR)).obj dR ⋙ M =
              (Functor.const (AdmissibleFixedModels (P := (U.val i).selected) n R dR)).obj (M.obj dR) :=
          Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (M.map_id dR))
        exact constSquare.trans
          (congrArg ((Functor.const (AdmissibleFixedModels (P := (U.val i).selected) n R dR)).obj)
            (localDataAt_coefficient A U names b data i)))
  exact (originalFixedEquivalence (P := (U.val i).selected) n R dR).inverse ⋙ middle ⋙
    (originalFixedEquivalence (P := (U.val i).selected) n S dS).functor

/-- 元native objectそのものをscalar extendし、generated fixedness proofsだけを付ける。 -/
theorem nativeCoefficientAt_object (i : J) (X : Models A U names R data.obj i) :
    ((nativeCoefficientAt A U names R data b i).obj X).val =
      (Specified.coefficientChange (U.val i).selected b).obj X.val := rfl

/-- 任意の固定native Hの像は、元specified係数functorによるHの像そのもの。 -/
theorem nativeCoefficientAt_map (i : J) {X Y : Models A U names R data.obj i} (H : X ⟶ Y) :
    ((nativeCoefficientAt A U names R data b i).map H).val =
      (Specified.coefficientChange (U.val i).selected b).map H.val := rfl

/-- 固定条件のみを忘れると、元specified係数functorと文字通り一致する。 -/
theorem nativeCoefficientAt_forget (i : J) :
    nativeCoefficientAt A U names R data b i ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ Specified.coefficientChange (U.val i).selected b := rfl

/-- 元fullJ retained rows間のordinary NatTrans。targetも元Jの全independent fixed models。 -/
def nativeCoefficientRows : rows A U names kept trees keptRelations keptPartials R data.obj ⟶
    rows A U names kept trees keptRelations keptPartials S ((admissibleDataChange b).obj data).obj where
  app X := (nativeCoefficientAt A U names R data b X.unop).toCatHom
  naturality {X Y} f := by
    apply Cat.ext
    apply fixed_native_functor_eq
      (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
        (names Y.unop) (U.val Y.unop)) S
      (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
        (names Y.unop) (U.val Y.unop) S ((admissibleDataChange b).obj data).obj)
    simp only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor]
    let rep := restrictRepresentative (A.rep f.unop) (U.val Y.unop) (U.val X.unop)
      (U.property.representative f.unop)
    change (pullback A U names kept trees keptRelations keptPartials R data.obj f.unop ⋙
        nativeCoefficientAt A U names R data b Y.unop) ⋙ Functor.Fiber.fiberInclusion =
      (nativeCoefficientAt A U names R data b X.unop ⋙
        pullback A U names kept trees keptRelations keptPartials S
          ((admissibleDataChange b).obj data).obj f.unop) ⋙ Functor.Fiber.fiberInclusion
    calc
      _ = (pullback A U names kept trees keptRelations keptPartials R data.obj f.unop ⋙
          Functor.Fiber.fiberInclusion) ⋙ Specified.coefficientChange (U.val Y.unop).selected b := by
        rw [Functor.assoc, nativeCoefficientAt_forget, ← Functor.assoc]
      _ = Functor.Fiber.fiberInclusion ⋙
          (Specified.pullback rep R ⋙ Specified.coefficientChange (U.val Y.unop).selected b) := by
        rw [pullback_forget, Functor.assoc]
      _ = Functor.Fiber.fiberInclusion ⋙
          (Specified.coefficientChange (U.val X.unop).selected b ⋙ Specified.pullback rep S) := by
        rw [Specified.coefficient_square rep b]
      _ = (nativeCoefficientAt A U names R data b X.unop ⋙ Functor.Fiber.fiberInclusion) ⋙
          Specified.pullback rep S := by rw [nativeCoefficientAt_forget, Functor.assoc]
      _ = _ := by
        conv_rhs => rw [Functor.assoc, pullback_forget]
        rfl

/-- 同じnative restricted representativeの係数平方から生成された全fixed-row χ。 -/
def nativeCoefficientChi {i l : J} (f : i ⟶ l) :
    pullback A U names kept trees keptRelations keptPartials R data.obj f ⋙ nativeCoefficientAt A U names R data b i ≅
      nativeCoefficientAt A U names R data b l ⋙
        pullback A U names kept trees keptRelations keptPartials S ((admissibleDataChange b).obj data).obj f :=
  Cat.Hom.toNatIso (eqToIso ((nativeCoefficientRows A U names kept trees keptRelations keptPartials R data b).naturality f.op))

/-- whole fixed χは、全native Hに対する実naturality squareを持つ。 -/
theorem nativeCoefficientChi_allH {i l : J} (f : i ⟶ l)
    {X Y : Models A U names R data.obj l} (H : X ⟶ Y) :
    (pullback A U names kept trees keptRelations keptPartials R data.obj f ⋙
      nativeCoefficientAt A U names R data b i).map H ≫
        (nativeCoefficientChi A U names kept trees keptRelations keptPartials R data b f).hom.app Y =
      (nativeCoefficientChi A U names kept trees keptRelations keptPartials R data b f).hom.app X ≫
        (nativeCoefficientAt A U names R data b l ⋙
          pullback A U names kept trees keptRelations keptPartials S ((admissibleDataChange b).obj data).obj f).map H :=
  (nativeCoefficientChi A U names kept trees keptRelations keptPartials R data b f).hom.naturality H

/-- 抽象functor上で完結する単一helperで、generated χを元のnative係数χへ同定する。 -/
theorem nativeCoefficientChi_native {i l : J} (f : i ⟶ l) (Y : Models A U names R data.obj l) :
    ((nativeCoefficientChi A U names kept trees keptRelations keptPartials R data b f).hom.app Y).val =
      (eqToIso (Specified.coefficient_square
        (restrictRepresentative (A.rep f) (U.val i) (U.val l) (U.property.representative f)) b)).hom.app Y.val := by
  let rep := restrictRepresentative (A.rep f) (U.val i) (U.val l) (U.property.representative f)
  let F := pullback A U names kept trees keptRelations keptPartials R data.obj f ⋙ nativeCoefficientAt A U names R data b i
  let G := nativeCoefficientAt A U names R data b l ⋙
    pullback A U names kept trees keptRelations keptPartials S ((admissibleDataChange b).obj data).obj f
  let I := (Functor.Fiber.fiberInclusion : Models A U names R data.obj l ⥤ Specified.Models (U.val l).selected R)
  let Q := (Functor.Fiber.fiberInclusion : Models A U names S ((admissibleDataChange b).obj data).obj i ⥤
    Specified.Models (U.val i).selected S)
  let L := Specified.pullback rep R ⋙ Specified.coefficientChange (U.val i).selected b
  let M := Specified.coefficientChange (U.val l).selected b ⋙ Specified.pullback rep S
  let eCat := (nativeCoefficientRows A U names kept trees keptRelations keptPartials R data b).naturality f.op
  have native : L = M := Specified.coefficient_square rep b
  have left : F ⋙ Q = I ⋙ L := by
    dsimp only [F, Q, I, L]
    rw [Functor.assoc, nativeCoefficientAt_forget, ← Functor.assoc, pullback_forget, Functor.assoc]
  have right : G ⋙ Q = I ⋙ M := by
    dsimp only [G, Q, I, M]
    rw [Functor.assoc, pullback_forget, ← Functor.assoc, nativeCoefficientAt_forget, Functor.assoc]
  have leftCat :
      ((rows A U names kept trees keptRelations keptPartials R data.obj).map f.op ≫
        (nativeCoefficientRows A U names kept trees keptRelations keptPartials R data b).app (op i)).toFunctor ⋙ Q =
      I ⋙ L := by
    change F ⋙ Q = I ⋙ L
    exact left
  have rightCat :
      ((nativeCoefficientRows A U names kept trees keptRelations keptPartials R data b).app (op l) ≫
        (rows A U names kept trees keptRelations keptPartials S
          ((admissibleDataChange b).obj data).obj).map f.op).toFunctor ⋙ Q = I ⋙ M := by
    change G ⋙ Q = I ⋙ M
    exact right
  exact TensorTheory.FixedRetained.combined_transport_native
    (C := (rows A U names kept trees keptRelations keptPartials R data.obj).obj (op l))
    (T := (rows A U names kept trees keptRelations keptPartials S
      ((admissibleDataChange b).obj data).obj).obj (op i))
    (D := Specified.Models (U.val l).selected R)
    (E := Specified.Models (U.val i).selected S)
    (I := I) (Q := Q) (L := L) (M := M) eCat native leftCat rightCat Y
    ((nativeCoefficientChi A U names kept trees keptRelations keptPartials R data b f).hom.app Y).val
    ((eqToIso native).hom.app Y.val) HEq.rfl HEq.rfl

/-- actual fullJ係数輸送。Jやtarget独立モデル集合をR-legal subsetへ変更しない。 -/
def nativeTotalCoefficientChange : Total A U names kept trees keptRelations keptPartials R data.obj ⥤
    Total A U names kept trees keptRelations keptPartials S ((admissibleDataChange b).obj data).obj :=
  Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange
    (nativeCoefficientRows A U names kept trees keptRelations keptPartials R data b))

/-- 全J係数輸送は元objectのtheory labelをそのまま保つ。 -/
theorem native_total_coefficient_base (X : Total A U names kept trees keptRelations keptPartials R data.obj) :
    ((nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data b).obj X).base = X.base := rfl

/-- 全J係数輸送のfiberは元specified modelの実係数像そのもの。 -/
theorem native_total_coefficient_object (X : Total A U names kept trees keptRelations keptPartials R data.obj) :
    ((nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data b).obj X).fiber.val =
      (Specified.coefficientChange (U.val X.base).selected b).obj X.fiber.val := rfl

/-- 任意total Hの元base arrowを係数輸送後も保つ。 -/
theorem native_total_coefficient_Hbase {X Y : Total A U names kept trees keptRelations keptPartials R data.obj}
    (H : X ⟶ Y) :
    ((nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data b).map H).base = H.base := rfl

/-- 任意total Hのnative成分は元scalar mapと元χの合成。 -/
theorem native_total_coefficient_H {X Y : Total A U names kept trees keptRelations keptPartials R data.obj}
    (H : X ⟶ Y) :
    HEq (((nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data b).map H).fiber.val)
      ((Specified.coefficientChange (U.val X.base).selected b).map H.fiber.val ≫
        (eqToIso (Specified.coefficient_square
          (restrictRepresentative (A.rep H.base) (U.val X.base) (U.val Y.base)
            (U.property.representative H.base)) b)).hom.app Y.fiber.val) := by
  change HEq
    (((nativeCoefficientAt A U names R data b X.base).map H.fiber).val ≫
      ((nativeCoefficientChi A U names kept trees keptRelations keptPartials R data b H.base).hom.app Y.fiber).val) _
  rw [nativeCoefficientAt_map, nativeCoefficientChi_native]
  rfl

/-- 全independent endpoint比較とそのinverseを元generic functorで輸送する。 -/
def nativeTotalCoefficientChanges :
    ChangeGroupoid (Total A U names kept trees keptRelations keptPartials R data.obj) ⥤
      ChangeGroupoid (Total A U names kept trees keptRelations keptPartials S ((admissibleDataChange b).obj data).obj) :=
  mapChanges (nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data b)

/-- 全endpoint比較の元isoとinverseを既generic arrow輸送で保つ。 -/
theorem native_total_coefficient_comparison
    {X Y : ChangeGroupoid (Total A U names kept trees keptRelations keptPartials R data.obj)} (c : X ⟶ Y) :
    ((nativeTotalCoefficientChanges A U names kept trees keptRelations keptPartials R data b).map c).iso =
      (nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data b).mapArrow.mapIso c.iso := rfl

/-- 実fullJ係数functorを既generic nerveの全有限長へ作用させる。 -/
def nativeTotalCoefficientNerve (n : ℕ) :
    ChangeNerveGroupoid (Total A U names kept trees keptRelations keptPartials R data.obj) n ⥤
      ChangeNerveGroupoid (Total A U names kept trees keptRelations keptPartials S ((admissibleDataChange b).obj data).obj) n :=
  changeNerveMap (nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data b) n

/-- 共有中間endpointを含む既Segal比較と実係数輸送の自然性。 -/
def nativeTotalCoefficientSegal (n : ℕ) :
    nativeTotalCoefficientNerve A U names kept trees keptRelations keptPartials R data b (n + 2) ⋙
        (changeNerveSegalStep
          (Total A U names kept trees keptRelations keptPartials S ((admissibleDataChange b).obj data).obj) n).functor ≅
      (changeNerveSegalStep (Total A U names kept trees keptRelations keptPartials R data.obj) n).functor ⋙
        changeNervePairMap (nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data b) n :=
  changeNerveSegalStep_naturality (nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data b) n

end Coefficients


end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained



namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization
universe x
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)

/-- 各iの実共有preimageから元空Law共有presentationへの名前包含。 -/
private abbrev nativePreimageNames (i : J) :=
  RetainedPointwise.Specified.sharedNames (K := RawShared.presentation (k := k) K)
    (names i) (U.val i)

/-- 元global datumのnative unitを元共有preimageへ実pullbackした比較。 -/
def nativeDataUnitAt (i : J) (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) :
    RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
        (names i) (U.val i) R ((admissibleDataChange (𝟙 R)).obj data).obj ≅
      RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
        (names i) (U.val i) R data.obj :=
  (domainPullback (fixedNamesSubstitution (P := RawShared.presentation (k := k) K)
    (nativePreimageNames A U names i) R)).mapIso
      ((admissibleProperty R K).ι.mapIso (admissibleDataUnit R data))

/-- 元global datumのnative towerを元共有preimageへ実pullbackした比較。 -/
def nativeDataCompositionAt (i : J) {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K) :
    RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
        (names i) (U.val i) T ((admissibleDataChange c).obj ((admissibleDataChange b).obj data)).obj ≅
      RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
        (names i) (U.val i) T ((admissibleDataChange (b ≫ c)).obj data).obj :=
  (domainPullback (fixedNamesSubstitution (P := RawShared.presentation (k := k) K)
    (nativePreimageNames A U names i) T)).mapIso
      ((admissibleProperty T K).ι.mapIso (admissibleDataComposition b c data))

/-- 任意のindependent restricted modelの元native unitと実制限data unitのwhole平方。 -/
theorem nativeCoefficientAt_unit_square (i : J) (R : CommAlgCat.{u} k)
    (data : AdmissibleDiagrams R K) (X : Models A U names R data.obj i) :
    (fixedReduct (P := (U.val i).selected)
      (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
        (names i) (U.val i)) R).map
          ((scalarUnit (U.val i).selected R).hom.app X.val) ≫ eqToHom X.property =
      eqToHom (((nativeCoefficientAt A U names R data (𝟙 R) i).obj X).property) ≫
        (nativeDataUnitAt A U names i R data).hom := by
  let F := RawShared.presentation (k := k) K
  let m := nativePreimageNames A U names i
  let n := RetainedPointwise.Specified.retainedNames (K := F) (names i) (U.val i)
  let d := localDataAt A U names R data i
  let q := domainPullback (fixedNamesSubstitution (P := F) m R)
  let freeFixed : AdmissibleFixedModels (P := F) m R d := ⟨nativeDataModel R data, rfl⟩
  let coreX := ofOriginalFixed (P := (U.val i).selected) n R d X
  let coreChanged := (fixedCoefficientChange (P := (U.val i).selected) n (𝟙 R) d).obj coreX
  let freeChanged := (fixedCoefficientChange (P := F) m (𝟙 R) d).obj freeFixed
  have coreSquare := congrArg (fun h => h.hom)
    (fixed_coefficient_unit_reduct_square (P := (U.val i).selected) n R d coreX)
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom] at coreSquare
  change (fixedReduct (P := (U.val i).selected) n R).map
      ((scalarUnit (U.val i).selected R).hom.app X.val) ≫ eqToHom X.property =
    eqToHom (congrArg ObjectProperty.FullSubcategory.obj coreChanged.property) ≫
      (admissibleDataUnit R d).hom.hom at coreSquare
  have freeSquare := congrArg (fun h => h.hom)
    (fixed_coefficient_unit_reduct_square (P := F) m R d freeFixed)
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
    eqToHom_refl, Category.comp_id] at freeSquare
  -- 唯一のnative接続: 空Lawモデルのunitの元diagramは元global data unitそのもの。
  change q.map (admissibleDataUnit R data).hom.hom =
    eqToHom (congrArg ObjectProperty.FullSubcategory.obj freeChanged.property) ≫
      (admissibleDataUnit R d).hom.hom at freeSquare
  change (fixedReduct (P := (U.val i).selected) n R).map
      ((scalarUnit (U.val i).selected R).hom.app X.val) ≫ eqToHom X.property =
    eqToHom (((nativeCoefficientAt A U names R data (𝟙 R) i).obj X).property) ≫
      q.map (admissibleDataUnit R data).hom.hom
  rw [coreSquare, freeSquare]
  simp only [← Category.assoc, eqToHom_trans]

/-- 二段/直接の異なる実data fiberを元native towerと元data towerのwhole平方で比較する。 -/
theorem nativeCoefficientAt_tower_square (i : J) {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K)
    (X : Models A U names R data.obj i) :
    let Xb := (nativeCoefficientAt A U names R data b i).obj X
    let Xbc := (nativeCoefficientAt A U names S ((admissibleDataChange b).obj data) c i).obj Xb
    let Xdirect := (nativeCoefficientAt A U names R data (b ≫ c) i).obj X
    (fixedReduct (P := (U.val i).selected)
      (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
        (names i) (U.val i)) T).map
          ((scalarTower (U.val i).selected b c).hom.app X.val) ≫ eqToHom Xdirect.property =
      eqToHom Xbc.property ≫ (nativeDataCompositionAt A U names i b c data).hom := by
  let F := RawShared.presentation (k := k) K
  let m := nativePreimageNames A U names i
  let n := RetainedPointwise.Specified.retainedNames (K := F) (names i) (U.val i)
  let d := localDataAt A U names R data i
  let qT := domainPullback (fixedNamesSubstitution (P := F) m T)
  let freeFixed : AdmissibleFixedModels (P := F) m R d := ⟨nativeDataModel R data, rfl⟩
  let freeB := (fixedCoefficientChange (P := F) m b d).obj freeFixed
  let freeIterated := (fixedCoefficientChange (P := F) m c ((admissibleDataChange b).obj d)).obj freeB
  let freeDirect := (fixedCoefficientChange (P := F) m (b ≫ c) d).obj freeFixed
  let coreX := ofOriginalFixed (P := (U.val i).selected) n R d X
  let coreB := (fixedCoefficientChange (P := (U.val i).selected) n b d).obj coreX
  let coreIterated := (fixedCoefficientChange (P := (U.val i).selected) n c
    ((admissibleDataChange b).obj d)).obj coreB
  let coreDirect := (fixedCoefficientChange (P := (U.val i).selected) n (b ≫ c) d).obj coreX
  let Xb := (nativeCoefficientAt A U names R data b i).obj X
  let Xbc := (nativeCoefficientAt A U names S ((admissibleDataChange b).obj data) c i).obj Xb
  let Xdirect := (nativeCoefficientAt A U names R data (b ≫ c) i).obj X
  have coreSquare := congrArg (fun h => h.hom)
    (fixed_coefficient_tower_reduct_square (P := (U.val i).selected) n b c d coreX)
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom] at coreSquare
  change (fixedReduct (P := (U.val i).selected) n T).map
      ((scalarTower (U.val i).selected b c).hom.app X.val) ≫
        eqToHom (congrArg ObjectProperty.FullSubcategory.obj coreDirect.property) =
    eqToHom (congrArg ObjectProperty.FullSubcategory.obj coreIterated.property) ≫
      (admissibleDataComposition b c d).hom.hom at coreSquare
  have freeSquare := congrArg (fun h => h.hom)
    (fixed_coefficient_tower_reduct_square (P := F) m b c d freeFixed)
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom] at freeSquare
  -- nativeDataModelの元towerが元global datumのtowerと一致する箇所だけを開く。
  change qT.map (admissibleDataComposition b c data).hom.hom ≫
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj freeDirect.property) =
    eqToHom (congrArg ObjectProperty.FullSubcategory.obj freeIterated.property) ≫
      (admissibleDataComposition b c d).hom.hom at freeSquare
  change (fixedReduct (P := (U.val i).selected) n T).map
      ((scalarTower (U.val i).selected b c).hom.app X.val) ≫ eqToHom Xdirect.property =
    eqToHom Xbc.property ≫ qT.map (admissibleDataComposition b c data).hom.hom
  apply (cancel_mono (eqToHom (congrArg ObjectProperty.FullSubcategory.obj freeDirect.property))).1
  calc
    _ = (fixedReduct (P := (U.val i).selected) n T).map
        ((scalarTower (U.val i).selected b c).hom.app X.val) ≫
          eqToHom (congrArg ObjectProperty.FullSubcategory.obj coreDirect.property) := by
      simp only [Category.assoc, eqToHom_trans]
    _ = eqToHom (congrArg ObjectProperty.FullSubcategory.obj coreIterated.property) ≫
        (admissibleDataComposition b c d).hom.hom := coreSquare
    _ = _ := by
      rw [Category.assoc, freeSquare]
      simp only [← Category.assoc, eqToHom_trans]

/-- 任意restricted fixed Hについて、元native unitのwhole model自然性を保つ。 -/
theorem nativeCoefficientAt_unit_allH (i : J) (R : CommAlgCat.{u} k)
    (data : AdmissibleDiagrams R K) {X Y : Models A U names R data.obj i} (H : X ⟶ Y) :
    ((nativeCoefficientAt A U names R data (𝟙 R) i).map H).val ≫
        (scalarUnit (U.val i).selected R).hom.app Y.val =
      (scalarUnit (U.val i).selected R).hom.app X.val ≫ H.val :=
  (scalarUnit (U.val i).selected R).hom.naturality H.val

/-- 任意restricted fixed Hについて、元native towerのwhole model自然性を保つ。 -/
theorem nativeCoefficientAt_tower_allH (i : J) {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K)
    {X Y : Models A U names R data.obj i} (H : X ⟶ Y) :
    ((nativeCoefficientAt A U names S ((admissibleDataChange b).obj data) c i).map
        ((nativeCoefficientAt A U names R data b i).map H)).val ≫
          (scalarTower (U.val i).selected b c).hom.app Y.val =
      (scalarTower (U.val i).selected b c).hom.app X.val ≫
        ((nativeCoefficientAt A U names R data (b ≫ c) i).map H).val :=
  (scalarTower (U.val i).selected b c).hom.naturality H.val

/-- unitは異なるfixed-data fiberから同じ元native model categoryへのfunctor比較。 -/
def nativeUnitAt (i : J) (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) :
    nativeCoefficientAt A U names R data (𝟙 R) i ⋙ Functor.Fiber.fiberInclusion ≅
      (Functor.Fiber.fiberInclusion : Models A U names R data.obj i ⥤ Specified.Models (U.val i).selected R) :=
  isoWhiskerLeft Functor.Fiber.fiberInclusion (scalarUnit (U.val i).selected R)

/-- towerも二段/直接のfixed-data fiberを同一視せず元native categoryへ比較する。 -/
def nativeCompositionAt (i : J) {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K) :
    nativeCoefficientAt A U names R data b i ⋙
        nativeCoefficientAt A U names S ((admissibleDataChange b).obj data) c i ⋙
          Functor.Fiber.fiberInclusion ≅
      nativeCoefficientAt A U names R data (b ≫ c) i ⋙ Functor.Fiber.fiberInclusion :=
  isoWhiskerLeft Functor.Fiber.fiberInclusion (scalarTower (U.val i).selected b c)

/-- 全独立fixed endpoint比較上のunitは、生成した元native unitを既mapChangesIsoへ渡す。 -/
def nativeUnitChanges (i : J) (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) :=
  mapChangesIso (nativeUnitAt A U names i R data)

/-- 全独立fixed endpoint比較上のtowerも同じ元native comparisonを使用する。 -/
def nativeCompositionChanges (i : J) {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K) :=
  mapChangesIso (nativeCompositionAt A U names i b c data)

/-- unit比較の左endpointは元scalarUnit成分そのもの。右endpointとinverseも同じ既factory。 -/
theorem nativeUnitChanges_left (i : J) (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
    (Z : ChangeGroupoid (Models A U names R data.obj i)) :
    ((nativeUnitChanges A U names i R data).hom.app Z).iso.hom.left =
      (scalarUnit (U.val i).selected R).hom.app Z.of.left.val := rfl

/-- tower比較の左endpointも元scalarTower成分そのもの。 -/
theorem nativeCompositionChanges_left (i : J) {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K)
    (Z : ChangeGroupoid (Models A U names R data.obj i)) :
    ((nativeCompositionChanges A U names i b c data).hom.app Z).iso.hom.left =
      (scalarTower (U.val i).selected b c).hom.app Z.of.left.val := rfl

/-- 全有限長のunit比較を既changeNerveMapIsoから生成する。 -/
def nativeUnitNerve (i : J) (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) (n : ℕ) :=
  changeNerveMapIso (nativeUnitAt A U names i R data) n

/-- 全有限長のtower比較も既changeNerveMapIsoを使用する。 -/
def nativeCompositionNerve (i : J) {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K) (n : ℕ) :=
  changeNerveMapIso (nativeCompositionAt A U names i b c data) n

/-- 各chainの全vertexで元native scalarUnit成分をそのまま読む。 -/
theorem nativeUnitNerve_component (i : J) (R : CommAlgCat.{u} k)
    (data : AdmissibleDiagrams R K) (n : ℕ)
    (Z : ChangeNerveGroupoid (Models A U names R data.obj i) n) (v : Fin (n + 1)) :
    (((nativeUnitNerve A U names i R data n).hom.app Z).iso.app v).hom =
      (scalarUnit (U.val i).selected R).hom.app (Z.of.obj v).val := rfl

/-- 各chainの全vertexで元native scalarTower成分をそのまま読む。 -/
theorem nativeCompositionNerve_component (i : J) {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K) (n : ℕ)
    (Z : ChangeNerveGroupoid (Models A U names R data.obj i) n) (v : Fin (n + 1)) :
    (((nativeCompositionNerve A U names i b c data n).hom.app Z).iso.app v).hom =
      (scalarTower (U.val i).selected b c).hom.app (Z.of.obj v).val := rfl

section WholeJ
variable
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)

/-- 全独立retained modelにおいて、generated χは元unit modification squareを満たす。 -/
theorem nativeCoefficientChi_unit (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
    {i l : J} (f : i ⟶ l) (Y : Models A U names R data.obj l) :
    (scalarUnit (U.val i).selected R).hom.app
        ((pullback A U names kept trees keptRelations keptPartials R data.obj f).obj Y).val =
      ((nativeCoefficientChi A U names kept trees keptRelations keptPartials R data (𝟙 R) f).hom.app Y).val ≫
        (Specified.pullback (restrictRepresentative (A.rep f) (U.val i) (U.val l)
          (U.property.representative f)) R).map ((scalarUnit (U.val l).selected R).hom.app Y.val) := by
  rw [nativeCoefficientChi_native]
  have law := (chosenFullCoefficientFamily A U).interchange_coefficientUnit R f Y.val
  rw [eq_of_heq (chosenFullCoefficientFamily_coefficientUnit A U R i),
    eq_of_heq (chosenFullCoefficientFamily_coefficientUnit A U R l)] at law
  simpa only [chosenFullCoefficientFamily_theoryPullback,
    chosenFullCoefficientFamily_interchange, chosenRepresentativeChi] using law

/-- 全独立retained modelにおいて、generated χは元tower modification squareを満たす。 -/
theorem nativeCoefficientChi_tower {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K)
    {i l : J} (f : i ⟶ l) (Y : Models A U names R data.obj l) :
    (scalarTower (U.val i).selected b c).hom.app
        ((pullback A U names kept trees keptRelations keptPartials R data.obj f).obj Y).val ≫
      ((nativeCoefficientChi A U names kept trees keptRelations keptPartials R data (b ≫ c) f).hom.app Y).val =
    (Specified.coefficientChange (U.val i).selected c).map
        (((nativeCoefficientChi A U names kept trees keptRelations keptPartials R data b f).hom.app Y).val) ≫
      ((nativeCoefficientChi A U names kept trees keptRelations keptPartials S
        ((admissibleDataChange b).obj data) c f).hom.app
          ((nativeCoefficientAt A U names R data b l).obj Y)).val ≫
      (Specified.pullback (restrictRepresentative (A.rep f) (U.val i) (U.val l)
        (U.property.representative f)) T).map ((scalarTower (U.val l).selected b c).hom.app Y.val) := by
  simp only [nativeCoefficientChi_native]
  have law := (chosenFullCoefficientFamily A U).interchange_coefficientComposition b c f Y.val
  rw [eq_of_heq (chosenFullCoefficientFamily_coefficientComposition A U b c i),
    eq_of_heq (chosenFullCoefficientFamily_coefficientComposition A U b c l)] at law
  simpa only [chosenFullCoefficientFamily_theoryPullback, chosenFullCoefficientFamily_change,
    chosenFullCoefficientFamily_interchange, chosenRepresentativeChi, nativeCoefficientAt_object] using law

/-- 全J total objectのunit比較を元native ambient totalの実fiber inclusionから生成する。 -/
def nativeRetainedTotalUnit (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
    (X : Total A U names kept trees keptRelations keptPartials R data.obj) :
    (Pseudofunctor.CoGrothendieck.ι (chosenModels A U R).toPseudoFunctor' X.base).obj
        (((nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data (𝟙 R)).obj X).fiber.val) ≅
      (Pseudofunctor.CoGrothendieck.ι (chosenModels A U R).toPseudoFunctor' X.base).obj X.fiber.val :=
  (Pseudofunctor.CoGrothendieck.ι (chosenModels A U R).toPseudoFunctor' X.base).mapIso
    ((scalarUnit (U.val X.base).selected R).app X.fiber.val)

/-- unitのambient比較は元theory labelのidentity上にある。 -/
theorem nativeRetainedTotalUnit_base (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
    (X : Total A U names kept trees keptRelations keptPartials R data.obj) :
    (nativeRetainedTotalUnit A U names kept trees keptRelations keptPartials R data X).hom.base = 𝟙 X.base := rfl

/-- 全J total objectの二段/直接比較を元native ambient totalへ同時に入れる。 -/
def nativeRetainedTotalComposition {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K)
    (X : Total A U names kept trees keptRelations keptPartials R data.obj) :
    let Xb := (nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data b).obj X
    let Xbc := (nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials S
      ((admissibleDataChange b).obj data) c).obj Xb
    let Xdirect := (nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data (b ≫ c)).obj X
    (Pseudofunctor.CoGrothendieck.ι (chosenModels A U T).toPseudoFunctor' X.base).obj Xbc.fiber.val ≅
      (Pseudofunctor.CoGrothendieck.ι (chosenModels A U T).toPseudoFunctor' X.base).obj Xdirect.fiber.val :=
  (Pseudofunctor.CoGrothendieck.ι (chosenModels A U T).toPseudoFunctor' X.base).mapIso
    ((scalarTower (U.val X.base).selected b c).app X.fiber.val)

/-- towerのambient比較も元theory labelのidentityを保つ。 -/
theorem nativeRetainedTotalComposition_base {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K)
    (X : Total A U names kept trees keptRelations keptPartials R data.obj) :
    (nativeRetainedTotalComposition A U names kept trees keptRelations keptPartials b c data X).hom.base = 𝟙 X.base := rfl

/-- 全Jの任意total objectにおけるunitのnative成分とwhole retained dataの平方。 -/
theorem native_retained_total_unit_square (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
    (X : Total A U names kept trees keptRelations keptPartials R data.obj) :
    (fixedReduct (P := (U.val X.base).selected)
      (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
        (names X.base) (U.val X.base)) R).map
          ((scalarUnit (U.val X.base).selected R).hom.app X.fiber.val) ≫ eqToHom X.fiber.property =
      eqToHom (((nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data (𝟙 R)).obj X).fiber.property) ≫
        (nativeDataUnitAt A U names X.base R data).hom :=
  nativeCoefficientAt_unit_square A U names X.base R data X.fiber

/-- 全Jの任意total objectにおけるtowerのnative成分と両endpoint retained dataの平方。 -/
theorem native_retained_total_tower_square {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K)
    (X : Total A U names kept trees keptRelations keptPartials R data.obj) :
    let Xb := (nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data b).obj X
    let Xbc := (nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials S
      ((admissibleDataChange b).obj data) c).obj Xb
    let Xdirect := (nativeTotalCoefficientChange A U names kept trees keptRelations keptPartials R data (b ≫ c)).obj X
    (fixedReduct (P := (U.val X.base).selected)
      (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
        (names X.base) (U.val X.base)) T).map
          ((scalarTower (U.val X.base).selected b c).hom.app X.fiber.val) ≫ eqToHom Xdirect.fiber.property =
      eqToHom Xbc.fiber.property ≫ (nativeDataCompositionAt A U names X.base b c data).hom :=
  nativeCoefficientAt_tower_square A U names X.base b c data X.fiber

end WholeJ


end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
