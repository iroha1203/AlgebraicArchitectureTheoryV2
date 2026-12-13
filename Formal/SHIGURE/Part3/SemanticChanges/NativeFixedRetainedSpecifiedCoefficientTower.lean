import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientTowerSquares

/-! # Native coefficient composition on the specified retained fixed fibers -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization
universe x
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)

/-- Setting 7.1 tower helper. Restrict the Law-free shared presentation along the preimage of the
selected names to compare scalar extensions at one index. -/
private abbrev nativePreimageNames (i : J) :=
  RetainedPointwise.Specified.sharedNames (K := RawShared.presentation (k := k) K)
    (names i) (U.val i)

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
  exact NativeFixedReduct.reduct_tower_of_local_squares
    ((fixedReduct (P := (U.val i).selected) n T).map
      ((scalarTower (U.val i).selected b c).hom.app X.val))
    (qT.map (admissibleDataComposition b c data).hom.hom)
    (admissibleDataComposition b c d).hom.hom
    (congrArg ObjectProperty.FullSubcategory.obj coreIterated.property)
    (congrArg ObjectProperty.FullSubcategory.obj coreDirect.property)
    Xbc.property Xdirect.property
    (congrArg ObjectProperty.FullSubcategory.obj freeIterated.property)
    (congrArg ObjectProperty.FullSubcategory.obj freeDirect.property)
    (fixed_coefficient_tower_underlying_square (P := (U.val i).selected) n b c d coreX)
    (fixed_coefficient_tower_underlying_square (P := F) m b c d freeFixed)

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

/-- towerも二段/直接のfixed-data fiberを同一視せず元native categoryへ比較する。 -/
def nativeCompositionAt (i : J) {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K) :
    nativeCoefficientAt A U names R data b i ⋙
        nativeCoefficientAt A U names S ((admissibleDataChange b).obj data) c i ⋙
          Functor.Fiber.fiberInclusion ≅
      nativeCoefficientAt A U names R data (b ≫ c) i ⋙ Functor.Fiber.fiberInclusion :=
  Functor.isoWhiskerLeft Functor.Fiber.fiberInclusion (scalarTower (U.val i).selected b c)

/-- 全独立fixed endpoint比較上のtowerも同じ元native comparisonを使用する。 -/
def nativeCompositionChanges (i : J) {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K) :=
  mapChangesIso (nativeCompositionAt A U names i b c data)

/-- Construction 7.4 source rule. For admissible shared data the two coefficient maps give the
native tower comparison at the change's source. -/
theorem nativeCompositionChanges_left (i : J) {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K)
    (Z : ChangeGroupoid (Models A U names R data.obj i)) :
    ((nativeCompositionChanges A U names i b c data).hom.app Z).iso.hom.left =
      (scalarTower (U.val i).selected b c).hom.app Z.of.left.val := rfl

/-- Theorem 7.7 tower construction. Lift the specified fiber comparison for two composable scalar
maps to chains of arbitrary length. -/
def nativeCompositionNerve (i : J) {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K) (n : ℕ) :=
  changeNerveMapIso (nativeCompositionAt A U names i b c data) n

/-- Theorem 7.7 vertex rule. Evaluate the lifted tower at any vertex to compute with the selected
model's original scalar comparison. -/
theorem nativeCompositionNerve_component (i : J) {R S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (data : AdmissibleDiagrams R K) (n : ℕ)
    (Z : ChangeNerveGroupoid (Models A U names R data.obj i) n) (v : Fin (n + 1)) :
    (((nativeCompositionNerve A U names i b c data n).hom.app Z).iso.app v).hom =
      (scalarTower (U.val i).selected b c).hom.app (Z.of.obj v).val := rfl

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
