import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Whiskering

/-!
# 設定14.9(2) と定理14.10　固定図式と同定の輸送

## Implementation notes

記録が持つ同定は図式圏への関手の自然同型で表す。記録ごとに同定を
独立に選ぶ場合は構成8.8の端点を図式圏に取り、選んだ同定を対象に含める。
同定の存在だけを要求すると、比較射がどの同定を保つかを指定できない。
両方の表示で各頂点への作用を計算し、記録の同定を選んだ場合の一致を示す。
-/

open CategoryTheory CategoryTheory.Functor SHIGURE.ConstrainedChanges
universe u v u' v' i j i' j' w z

noncomputable section
namespace SHIGURE.Transport.Solution

variable {C : Type u} [Groupoid.{v} C] {D : Type u'} [Groupoid.{v'} D]
    {A : Type i} [Category.{j} A] {A' : Type i'} [Category.{j'} A']
    {K : Type w} [Category.{z} K]
    {X : C ⥤ (K ⥤ A)} {X' : D ⥤ (K ⥤ A')}
    (L : C ⥤ D) (F : A ⥤ A')
    (e : L ⋙ X' ≅ X ⋙ (whiskeringRight K A A').obj F)
    (d : K ⥤ A) (α : X ≅ (Functor.const C).obj d)

/-- 設定14.9(2)。記録から取り出す図式の比較と、記録に含まれる同定の像を合成する。 -/
def fixedIdentification : L ⋙ X' ≅ (Functor.const C).obj (d ⋙ F) :=
  e ≪≫ isoWhiskerRight α ((whiskeringRight K A A').obj F) ≪≫
    Functor.constComp C d ((whiskeringRight K A A').obj F)

/-- 設定14.9(2) の成分式。各頂点で元の同定に意味圏の関手を適用する。 -/
theorem fixedIdentification_hom_app (c : C) (k : K) :
    ((fixedIdentification L F e d α).hom.app c).app k =
      (e.hom.app c).app k ≫ F.map ((α.hom.app c).app k) := by
  change (e.hom.app c).app k ≫ F.map ((α.hom.app c).app k) ≫ 𝟙 _ = _
  rw [Category.comp_id]

/-- 定理14.10。記録の比較射に対する同定の自然性を各頂点で読む。 -/
theorem fixedIdentification_naturality {c c' : C} (f : c ⟶ c') (k : K) :
    (X'.map (L.map f)).app k ≫ ((fixedIdentification L F e d α).hom.app c').app k =
      ((fixedIdentification L F e d α).hom.app c).app k := by
  have h := (fixedIdentification L F e d α).hom.naturality f
  exact (NatTrans.congr_app h k).trans (Category.comp_id _)

/-- 定理14.10。輸送した同定は固定図式の各射についても可換である。 -/
theorem fixedIdentification_diagram (c : C) {k l : K} (g : k ⟶ l) :
    (X'.obj (L.obj c)).map g ≫ ((fixedIdentification L F e d α).hom.app c).app l =
      ((fixedIdentification L F e d α).hom.app c).app k ≫ F.map (d.map g) :=
  ((fixedIdentification L F e d α).hom.app c).naturality g

/-- 設定14.9(2)。構成8.8の端点関手を図式の取り出しに用いて、独立に選んだ同定を運ぶ。 -/
def fixedDiagramMap : EndpointFiber X d ⥤ EndpointFiber X' (d ⋙ F) :=
  endpointFiberMap L ((whiskeringRight K A A').obj F) e d (d ⋙ F) (Iso.refl _)

/-- 設定14.9(2) の固定図式付き記録の輸送は元の記録の輸送に射影される。 -/
theorem fixedDiagramMap_record (x : EndpointFiber X d) :
    ((fixedDiagramMap L F e d).obj x).fst = L.obj x.fst := rfl

/-- 設定14.9(2)。独立に選んだ同定も図式比較とその像の合成に移る。 -/
theorem fixedDiagramMap_iso (x : EndpointFiber X d) :
    ((fixedDiagramMap L F e d).obj x).iso = e.app x.fst ≪≫ isoWhiskerRight x.iso F := by
  apply Iso.ext
  change e.hom.app x.fst ≫ whiskerRight x.iso.hom F ≫ 𝟙 _ =
    e.hom.app x.fst ≫ whiskerRight x.iso.hom F
  rw [Category.comp_id]

/-- 設定14.9(2)。同定の各成分を比較の後に適用する式。 -/
theorem fixedDiagramMap_hom_app (x : EndpointFiber X d) (k : K) :
    ((fixedDiagramMap L F e d).obj x).iso.hom.app k =
      (e.hom.app x.fst).app k ≫ F.map (x.iso.hom.app k) :=
  NatTrans.congr_app (congrArg Iso.hom (fixedDiagramMap_iso L F e d x)) k

/-- 定理14.10。固定図式付き記録のすべての比較射を記録の関手で運ぶ。 -/
theorem fixedDiagramMap_map {x y : EndpointFiber X d} (f : x ⟶ y) :
    ((fixedDiagramMap L F e d).map f).fst = L.map f.fst := rfl

/-- 定理14.10。構成8.8の比較条件から、像の射が同定を各頂点で保つことを得る。 -/
theorem fixedDiagramMap_naturality {x y : EndpointFiber X d} (f : x ⟶ y) (k : K) :
    (X'.map (L.map f.fst)).app k ≫ ((fixedDiagramMap L F e d).obj y).iso.hom.app k =
      ((fixedDiagramMap L F e d).obj x).iso.hom.app k :=
  NatTrans.congr_app
    (endpointFiber_hom_condition X' (d ⋙ F) ((fixedDiagramMap L F e d).map f)) k

/-- 設定14.9(2)。記録の同定を選ぶと二つの輸送は自然同型の成分として一致する。 -/
theorem fixedDiagramMap_identification (c : C) :
    ((fixedDiagramMap L F e d).obj (endpointFiberObj X d c (α.app c))).iso =
      (fixedIdentification L F e d α).app c := by
  apply Iso.ext
  apply NatTrans.ext
  funext k
  exact (fixedDiagramMap_hom_app L F e d (endpointFiberObj X d c (α.app c)) k).trans
    (fixedIdentification_hom_app L F e d α c k).symm

end SHIGURE.Transport.Solution
