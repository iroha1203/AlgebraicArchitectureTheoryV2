import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientAction

/-! # Native coefficient unit on the specified retained fixed fibers -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization
universe x
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)

/-- Setting 7.1 unit helper. The preimage inclusion into the Law-free shared signature identifies
the reduct on which to check the scalar unit. -/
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

/-- 任意restricted fixed Hについて、元native unitのwhole model自然性を保つ。 -/
theorem nativeCoefficientAt_unit_allH (i : J) (R : CommAlgCat.{u} k)
    (data : AdmissibleDiagrams R K) {X Y : Models A U names R data.obj i} (H : X ⟶ Y) :
    ((nativeCoefficientAt A U names R data (𝟙 R) i).map H).val ≫
        (scalarUnit (U.val i).selected R).hom.app Y.val =
      (scalarUnit (U.val i).selected R).hom.app X.val ≫ H.val :=
  (scalarUnit (U.val i).selected R).hom.naturality H.val

/-- unitは異なるfixed-data fiberから同じ元native model categoryへのfunctor比較。 -/
def nativeUnitAt (i : J) (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) :
    nativeCoefficientAt A U names R data (𝟙 R) i ⋙ Functor.Fiber.fiberInclusion ≅
      (Functor.Fiber.fiberInclusion : Models A U names R data.obj i ⥤ Specified.Models (U.val i).selected R) :=
  Functor.isoWhiskerLeft Functor.Fiber.fiberInclusion (scalarUnit (U.val i).selected R)

/-- 全独立fixed endpoint比較上のunitは、生成した元native unitを既mapChangesIsoへ渡す。 -/
def nativeUnitChanges (i : J) (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) :=
  mapChangesIso (nativeUnitAt A U names i R data)

/-- unit比較の左endpointは元scalarUnit成分そのもの。右endpointとinverseも同じ既factory。 -/
theorem nativeUnitChanges_left (i : J) (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
    (Z : ChangeGroupoid (Models A U names R data.obj i)) :
    ((nativeUnitChanges A U names i R data).hom.app Z).iso.hom.left =
      (scalarUnit (U.val i).selected R).hom.app Z.of.left.val := rfl

/-- Theorem 7.7 unit construction. An admissible shared diagram supplies the fixed fiber unit lifted
by the nerve at each degree. -/
def nativeUnitNerve (i : J) (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) (n : ℕ) :=
  changeNerveMapIso (nativeUnitAt A U names i R data) n

/-- Theorem 7.7 vertex rule. The lifted unit acts through the native scalar unit on the selected
model underlying that vertex. -/
theorem nativeUnitNerve_component (i : J) (R : CommAlgCat.{u} k)
    (data : AdmissibleDiagrams R K) (n : ℕ)
    (Z : ChangeNerveGroupoid (Models A U names R data.obj i) n) (v : Fin (n + 1)) :
    (((nativeUnitNerve A U names i R data n).hom.app Z).iso.app v).hom =
      (scalarUnit (U.val i).selected R).hom.app (Z.of.obj v).val := rfl

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
