import Formal.SHIGURE.Part5.Transport.TensorClauseTheory

/-!
# 定理14.2　逐次代入による自然変換の引き戻しと一段の交換

## Implementation notes

外側の引き戻しを内側の交換に施すため、各対象で機能性が成り立つ
二つの図式の間の自然変換に、実際の構造保存射の引き戻しを適用する。
恒等解釈は恒等変換に、一段の解釈は変更後に再評価した交換に対応付ける。
-/

open CategoryTheory
universe u v w
noncomputable section
namespace SHIGURE.Transport.TensorClause.TheoryPath
open TensorDomainStructure

variable {k R : Type u} [CommRing k] [CommRing R] {S T : Signature.{u}}
  {C : Type v} [Category.{w} C]

/-- 一段における自然変換の作用。各成分にグラフを保存する射の引き戻しを使う。 -/
def stepMap {i : SemanticChanges.TensorTheory.Substitution k S T} (d : Translation i)
    {F G : C ⥤ Diagrams k T} (f : F ⟶ G)
    (hF : ∀ a p, Function.Injective (project ((d.graph p).eval (F.obj a))))
    (hG : ∀ a p, Function.Injective (project ((d.graph p).eval (G.obj a)))) :
    d.pullback F hF ⟶ d.pullback G hG where
  app a := d.map (f.app a) (hF a) (hG a)
  naturality a b g := TensorDomainStructure.hom_ext fun s =>
    congrArg (fun z : F.obj a ⟶ G.obj b => (z.val (i.onSort s)).hom) (f.naturality g)

/-- 一段の引き戻しにおける恒等射の計算。 -/
theorem stepMap_id {i : SemanticChanges.TensorTheory.Substitution k S T} (d : Translation i)
    (F : C ⥤ Diagrams k T)
    (h : ∀ a p, Function.Injective (project ((d.graph p).eval (F.obj a)))) :
    stepMap d (𝟙 F) h h = 𝟙 (d.pullback F h) :=
  NatTrans.ext (funext fun _ => TensorDomainStructure.hom_ext fun _ => rfl)

/-- グラフを使って、二つの図式の間の自然変換を逐次引き戻す。 -/
def mapNat (p : TheoryPath k S T) {F G : C ⥤ Diagrams k T} (f : F ⟶ G)
    (hF : (p.eval F).Dom) (hG : (p.eval G).Dom) :
    (p.eval F).get hF ⟶ (p.eval G).get hG := by
  induction p with
  | unit _ => exact f
  | step d => exact stepMap d f hF hG
  | comp p q ihp ihq =>
    exact ihp (ihq f hF.fst hG.fst) hF.snd hG.snd

/-- 一段での自然変換の引き戻しの成分は、定理14.2 のグラフ保存から得られる射である。 -/
theorem mapNat_step_app {i : SemanticChanges.TensorTheory.Substitution k S T}
    (d : Translation i) {F G : C ⥤ Diagrams k T} (f : F ⟶ G)
    (hF : ((step d).eval F).Dom) (hG : ((step d).eval G).Dom) (a : C) :
    ((step d).mapNat f hF hG).app a = d.map (f.app a) (hF a) (hG a) := rfl

/-- 逐次代入で引き戻した恒等変換。 -/
theorem mapNat_id (p : TheoryPath k S T) (F : C ⥤ Diagrams k T) (h : (p.eval F).Dom) :
    p.mapNat (𝟙 F) h h = 𝟙 ((p.eval F).get h) := by
  induction p with
  | unit _ => rfl
  | step d => exact stepMap_id d F h
  | comp p q ihp ihq =>
    change p.mapNat (q.mapNat (𝟙 F) h.fst h.fst) h.snd h.snd = _
    rw [ihq]
    exact ihp _ _

/-- 評価する二つの図式が等しいとき、引き戻しによる同定の移送を計算する。 -/
theorem mapNat_transport (p : TheoryPath k S T) {F G : C ⥤ Diagrams k T} (e : F = G)
    (hF : (p.eval F).Dom) (hG : (p.eval G).Dom) :
    p.mapNat (eqToHom e) hF hG = eqToHom (by subst G; rfl) := by
  subst G
  exact p.mapNat_id F hF

variable [Algebra k R]

/-- 定理14.2 の恒等解釈。係数を拡大した全図式の恒等変換を与える。 -/
theorem interchange_unit (F : Source k R C S) :
    ((unit (k := k) S).interchange F trivial).hom = 𝟙 (extend F) := rfl

end SHIGURE.Transport.TensorClause.TheoryPath
