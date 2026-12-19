import Formal.SHIGURE.Part5.Diagnostics.OrderedRename
import Formal.SHIGURE.Part5.Transport.MateComplete
import Formal.SHIGURE.Part5.Transport.MateFull

/-!
# 構成16.2a　定理15.2 の生成比較による原始事実と支持の同定

## Implementation notes

定理15.2 の完全な正方形について、ファイバーの包含で mate の成分を全体圏に戻す。
任意の同型を二経路の間に取るだけでは、同じ出発点から送った事実が対応するとは限らない。
そこで単位・合成比較・余単位の式を構成14.4 の標準射で計算してから、原始事実に適用する。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

section
variable {M N : Type*} [Category M] [Category N] {π : M ⥤ N} {a b c d : N}
  {p : a ≅ b} {q : a ≅ c} {s : b ≅ d} {t : c ≅ d}
  (P : FiberLift π p) (Q : FiberLift π q) (S : FiberLift π s) (T : FiberLift π t)
  (H : FiberLift π (p ≪≫ s)) (h : p ≪≫ s = q ≪≫ t)
  (R : FiberLift π p.symm) (U : FiberLift π t.symm) (Z : π.Fiber b)

/-- 構成16.2a に用いる全体圏の同型。設定15.1 の可換正方形と構成14.4 の
各方向の持ち上げに定理15.2 の完全輸送の場合を適用する。 -/
def mateTotal : (Q.obj (R.obj Z)).val ≅ (U.obj (S.obj Z)).val :=
  (Functor.Fiber.fiberInclusion (p := π) (S := c)).mapIso
    ((Beck.fullComparison P Q S T H h R U).app Z)

/-- 定理15.2 の生成式との照合。設定15.1 の二随伴は定理14.5 の同値から得る。 -/
theorem mateTotal_hom :
    (mateTotal P Q S T H h R U Z).hom =
      ((Beck.generated (P.equivalence R).toAdjunction (T.equivalence U).toAdjunction
        (Beck.fullIso P Q S T H h)).app Z).val := rfl

/-- 構成16.2a の二経路の照合。設定15.1 の完全な正方形で、構成14.4 の標準射に
沿った二通りの輸送が定理15.2 の生成比較によって一致する。 -/
theorem mateTotal_paths :
    (R.iso Z ≪≫ Q.iso (R.obj Z)) ≪≫ mateTotal P Q S T H h R U Z =
      S.iso Z ≪≫ U.iso (S.obj Z) := by
  apply Iso.ext
  rw [Iso.trans_hom, mateTotal_hom, Beck.generated_app]
  change ((R.iso Z).hom ≫ (Q.iso (R.obj Z)).hom) ≫
    ((T.equivalence U).unit.app (Q.obj (R.obj Z))).val ≫
    (U.functor.map ((Beck.fullIso P Q S T H h).hom.app (R.obj Z))).val ≫
    (U.functor.map (S.functor.map (X := P.obj (R.obj Z)) (Y := Z)
      ((P.equivalence R).counit.app Z))).val =
      (S.iso Z).hom ≫ (U.iso (S.obj Z)).hom
  simp only [FiberLift.equivalence_unit_app_val, FiberLift.functor_map_val,
    Beck.fullIso_hom_app_val, FiberLift.equivalence_counit_app_val,
    Functor.comp_obj, FiberLift.functor_obj, Category.assoc,
    Iso.hom_inv_id_assoc]
end

variable {I : Type u} {K : I → Type u} {a b c d : Base K}
  {p : a ≅ b} {q : a ≅ c} {s : b ≅ d} {t : c ≅ d}

variable (P : FiberLift (Total.projection K (native I)) p)
  (Q : FiberLift (Total.projection K (native I)) q)
  (S : FiberLift (Total.projection K (native I)) s)
  (T : FiberLift (Total.projection K (native I)) t)
  (H : FiberLift (Total.projection K (native I)) (p ≪≫ s)) (h : p ≪≫ s = q ≪≫ t)
  (R : FiberLift (Total.projection K (native I)) p.symm)
  (U : FiberLift (Total.projection K (native I)) t.symm)
  (Z : (Total.projection K (native I)).Fiber b)

/-- 構成16.2a の原始事実に対する二経路の一致。設定15.1 の完全輸送では
構成14.4 の任意の評価 Atom の入力と値を同時に運べる。 -/
theorem mateTotal_facts (x : EvaluationAtom Z.val.obj.model.obj) :
    Rename.facts (mateTotal P Q S T H h R U Z)
      (Rename.facts (Q.iso (R.obj Z)) (Rename.facts (R.iso Z) x)) =
    Rename.facts (U.iso (S.obj Z)) (Rename.facts (S.iso Z) x) := by
  rw [← Rename.facts_comp (R.iso Z), ← Rename.facts_comp, mateTotal_paths, Rename.facts_comp]

/-- 構成16.2a の観測値の照合。設定15.1 の完全な正方形の出発点で量と入力を
指定し、定理14.5 の観測の式で二経路の値を定理15.2 の mate に沿って比較する。 -/
theorem mateTotal_observe (k : Z.val.obj.lang.P.signature.Quantity)
    (x : Assignment Z.val.obj.model.obj.carrier
      (Z.val.obj.lang.P.signature.quantityArity k).inputs) :
    let D := R.iso Z ≪≫ Q.iso (R.obj Z)
    let V := S.iso Z ≪≫ U.iso (S.obj Z)
    let e := mateTotal P Q S T H h R U Z
    Base.pointEquiv ((Total.projection K (native I)).mapIso e)
      (Native.observe (Q.obj (R.obj Z)).val (D.hom.map.lang.names.onQuantity k)
        (Native.mapInputs D.hom.map x
          (congrArg Arity.inputs (D.hom.map.lang.names.quantityArity k)))) =
      Native.observe (U.obj (S.obj Z)).val (V.hom.map.lang.names.onQuantity k)
        (Native.mapInputs V.hom.map x
          (congrArg Arity.inputs (V.hom.map.lang.names.quantityArity k))) := by
  intro D V e
  rw [Native.observe_map D.hom, Native.observe_map V.hom]
  change Base.point e.hom.base (Base.point D.hom.base (Native.observe Z.val k x)) = _
  rw [← Base.point_comp]
  exact congrArg (fun f : Z.val ≅ (U.obj (S.obj Z)).val =>
    Base.point f.hom.base (Native.observe Z.val k x)) (mateTotal_paths P Q S T H h R U Z)

/-- 構成16.2a の所属列の照合。設定15.1 の完全な正方形の一方で指定した
Atom と追加の参照を取り、他方の指定 Atom の宣言は定理15.2 の mate から求める。 -/
theorem mateTotal_bits {V : DeclarationContext (Q.obj (R.obj Z)).val.obj.lang.P}
    (C : DeclarationCover V) (refs : (Q.obj (R.obj Z)).val.base.lang.Index →
      Set (Declaration (Q.obj (R.obj Z)).val.obj.lang.P)) :
    let e := mateTotal P Q S T H h R U Z
    let i := Total.indices ((Total.projection K (native I)).mapIso e)
    let n := voc e
    let moved := fun j => insert
      (Declaration.ofFact (P := (U.obj (S.obj Z)).val.obj.lang.P) ((U.obj (S.obj Z)).val.atom j))
      (Exact.declarations n '' refs (i.symm j))
    (fun j => bits (moveCover n C) moved (i j)) =
      bits C (fun j => insert (Declaration.ofFact ((Q.obj (R.obj Z)).val.atom j)) (refs j)) := by
  intro e i n moved
  apply move_bits i n
  intro j
  simp only [moved, Equiv.symm_apply_apply, Set.image_insert_eq]
  congr 1
  exact (congrArg (Declaration.ofFact (P := (U.obj (S.obj Z)).val.obj.lang.P))
    (Rename.selected e j).symm).trans (Rename.label e _)

end SHIGURE.Diagnostic.Refinement
