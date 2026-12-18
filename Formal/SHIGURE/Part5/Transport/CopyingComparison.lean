import Formal.SHIGURE.Part3.SemanticChanges.CopyingTheorySemantics
import Formal.SHIGURE.Part5.Transport.ObservedInterchange

/-!
# 定理14.2　複製方式の大域比較と貼り合わせ

## Implementation notes

係数変更は相対 Zariski テストの制限である。分裂を大域的に選ぶ仮定を
避けるため、原始担体の写像は層の射として比較し、各テストへの評価には
第4章の sections を用いる。遷移同型の両端が異なる場合も扱う。
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite
namespace SHIGURE.Transport
open Copying SemanticChanges SemanticChanges.CopyingTheory

variable {S T : Theory.{u}} {X Y : Scheme.{u}} (i : Interpretation S T) (f : Y ⟶ X)

/-- 第7章の単位と合成を備えた複製方式。 -/
abbrev copyingFamily : CoefficientTheoryFamily Scheme.{u}ᵒᵖ Theory.{u} :=
  copyingRows.assemble copyingUnitNatural copyingCompNatural

/-- 関手の同定を一つの担体へ射影すると、成分の輸送は担体の同定だけで決まる。 -/
private theorem functor_sort {F G : Models T X ⥤ Models S Y} (p : F = G)
    (A : Models T X) (s : S.signature.SortType) :
    HEq (((eqToIso p).hom.app A).hom.onSort s) (𝟙 ((F.obj A).obj.carrier s)) := by
  cases p
  exact HEq.rfl

/-- 局所分裂実現上の大域比較は、原始担体の層で恒等になる。 -/
theorem copy_interchange_sort (A : Models T X) (s : S.signature.SortType) :
    ((CopyingTheory.interchange i f).hom.app A).hom.onSort s =
      𝟙 (((restrictCopyingCoefficients T f).obj A).obj.carrier (i.onSort s)) := by
  unfold CopyingTheory.interchange
  exact eq_of_heq (functor_sort (CopyingTheory.coefficient_square i f) A s)

/-- 基底変更と理論変更の順を交換しても、重なりでの同一視は同じ写像である。
各 sort 上で任意の状態の置換を許す。 -/
theorem copy_transition {A D : Models T X} (φ : A ≅ D) (s : S.signature.SortType) :
    (((CopyingTheory.pullback i X ⋙ restrictCopyingCoefficients S f).map φ.hom).hom.onSort s =
      ((restrictCopyingCoefficients T f ⋙ CopyingTheory.pullback i Y).map φ.hom).hom.onSort s) ∧
    (((CopyingTheory.pullback i X ⋙ restrictCopyingCoefficients S f).map φ.inv).hom.onSort s =
      ((restrictCopyingCoefficients T f ⋙ CopyingTheory.pullback i Y).map φ.inv).hom.onSort s) :=
  ⟨rfl, rfl⟩

/-- 係数環射に対応する第4章の係数変更で自然同型を得る。 -/
def copyingRing {R R' : Type u} [CommRing R] [CommRing R'] (b : R →+* R') :
    CopyingTheory.pullback i (Spec (CommRingCat.of R)) ⋙
        restrictCopyingCoefficients S (Spec.map (CommRingCat.ofHom b)) ≅
      restrictCopyingCoefficients T (Spec.map (CommRingCat.ofHom b)) ⋙
        CopyingTheory.pullback i (Spec (CommRingCat.of R')) :=
  CopyingTheory.interchange i (Spec.map (CommRingCat.ofHom b))

/-- 相対テスト上の切断を、全ての構造保存射とともに評価する。 -/
def sectionRead (T : Theory.{u}) (U : (Over X)ᵒᵖ) : Models T X ⥤ Structure T.signature where
  obj A := A.obj.sections U
  map h := SheafStructure.Hom.sections h.hom U
  map_id _ := StructureMap.ext (fun _ _ => rfl)
  map_comp _ _ := StructureMap.ext (fun _ _ => rfl)

/-- 第7章の関手の組み立てが与える同型を、テスト上の全ての観測事実で同定する。 -/
theorem copying_atoms (U : (Over Y)ᵒᵖ) :
    interchangeAtoms copyingFamily f.op (Theory.ofInterpretation i) (sectionRead S U) =
      Functor.isoWhiskerRight (CopyingTheory.interchange i f)
        (sectionRead S U ⋙ evaluationAtoms S.signature) := by
  have h : copyingFamily.interchange f.op (Theory.ofInterpretation i) =
      CopyingTheory.interchange i f :=
    copyingRows.readInterchange copyingUnitNatural copyingCompNatural f.op
      (Theory.ofInterpretation i)
  exact congrArg (fun e => Functor.isoWhiskerRight e (sectionRead S U ⋙ evaluationAtoms S.signature)) h

end SHIGURE.Transport
