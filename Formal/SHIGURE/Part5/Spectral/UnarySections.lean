import Formal.SHIGURE.Part5.Spectral.UnaryNatural
import Formal.SHIGURE.Part2.Families.SchemeRealizations

/-!
# 構成D.7・16.31　原始線形式が定める加群層の射

## Implementation notes

第6章の実現の担体は有限局所自由層で、大域切断の基底は一般には選べない。
各開集合で同じ式を評価し、係数と原始操作の制限則から層の射を構成する。
実現の射についても同じ半線形性を係数環の恒等射に適用する。こうして
定理D.8 のフレーム変更で使う可換性は、逆射を選ぶ前から得られる。
-/

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.TensorRealization SHIGURE.RealizationFamilies

noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral.Unary

variable {k : Type u} [CommRing k] {sig : Signature.{u}} {a d : sig.SortType}
    (t : Unary k sig a d)

/-- 構成D.7 の評価の API 補題。第6章の原始操作を保つ射では、各 sort の
線形性と二種類の保存則が `eval_semilinear` の仮定を与える。 -/
theorem eval_map {R : Type u} [CommRing R] (c : k →+* R)
    {A B : TensorStructure R sig} (m : A ⟶ B) (x : A.carrier a) :
    m.onSort d (t.eval c A x) = t.eval c B (m.onSort a x) := by
  refine eval_semilinear c c (RingHom.id R) A B (fun s => m.onSort s)
    (fun _ => rfl) (fun s => map_zero (m.onSort s)) (fun s => map_add (m.onSort s))
    (fun s => (m.onSort s).map_smul) ?_ t x
  rintro (f | q) y
  · exact m.preservesTotal f y
  · exact m.preservesQuantity q y

variable {X : Scheme.{u}}

/-- 構成D.7 の評価の API 補題。第6章の基底射と担体の制限写像を使い、
任意の開集合の包含に沿って係数と原始操作の両方を制限する。 -/
theorem eval_sections_restrict (b : X ⟶ Spec (CommRingCat.of k))
    (A : SchemeTensorStructure X sig) {U V : X.Opens} (inside : V ≤ U)
    (x : (A.carrier a).val.obj (op U)) :
    (A.carrier d).val.map (homOfLE inside).op
        (t.eval (sectionBaseMap b U) (sectionsStructure A U) x) =
      t.eval (sectionBaseMap b V) (sectionsStructure A V)
        ((A.carrier a).val.map (homOfLE inside).op x) := by
  let i := (homOfLE inside).op
  refine eval_semilinear (sectionBaseMap b U) (sectionBaseMap b V) (X.presheaf.map i).hom
    (sectionsStructure A U) (sectionsStructure A V) (fun s => (A.carrier s).val.map i)
    (fun r => DFunLike.congr_fun (sectionBaseMap_restrict b inside) r)
    (fun s => map_zero ((A.carrier s).val.map i).hom)
    (fun s => map_add ((A.carrier s).val.map i).hom)
    (fun s => (A.carrier s).val.map_smul i) ?_ t x
  rintro (f | q) y
  · exact sectionsStructure_total_restrict A inside f y
  · exact sectionsStructure_quantity_restrict A inside q y

variable {P : AffineLawPresentation k sig} {rank : sig.SortType → ℕ}
    {b : X ⟶ Spec (CommRingCat.of k)}

/-- 構成D.7・16.31 の原始線形式から第6章の実現の担体間に得る加群層の射。
始域と終域の sort を一致させると、特性多項式を取る自己準同型を得る。 -/
def sheafMap (E : SchemeRealization P rank b) : E.obj.carrier a ⟶ E.obj.carrier d where
  val :=
    { app U := ModuleCat.ofHom (t.eval (sectionBaseMap b U.unop) (sectionsStructure E.obj U.unop))
      naturality {U V} i := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (t.eval_sections_restrict b E.obj (leOfHom i.unop) x).symm }

/-- 構成D.7 の `sheafMap` の切断での計算則。第6章の実現と任意の開集合を取る。 -/
theorem sheafMap_app (E : SchemeRealization P rank b) (U : X.Opens)
    (x : (E.obj.carrier a).val.obj (op U)) :
    (t.sheafMap E).val.app (op U) x =
      t.eval (sectionBaseMap b U) (sectionsStructure E.obj U) x := rfl

/-- 定理D.8・16.32 の同変性に使う API 補題。第6章の同じ基底射上の
任意の実現の射は、構成D.7 の式から得た層の射と可換する。 -/
theorem sheafMap_naturality {E F : SchemeRealization P rank b} (m : E ⟶ F) :
    t.sheafMap E ≫ m.hom.onSort d = m.hom.onSort a ≫ t.sheafMap F := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact t.eval_map (sectionBaseMap b U.unop) (sectionsStructureMap m.hom U.unop) x

end SHIGURE.Diagnostic.Spectral.Unary
