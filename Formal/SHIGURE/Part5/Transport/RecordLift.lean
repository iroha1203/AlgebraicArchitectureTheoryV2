import Formal.SHIGURE.Part5.Transport.RecordCoherence
import Formal.SHIGURE.Part5.Transport.RecordWitness

/-!
# 命題14.6　記録のファイバーにおける比較

## Implementation notes

証人を含む全体圏での標準射を記録のファイバーの輸送に渡す。
ファイバーの底は記録から読める底との等式を持つので、等式を消去してから
標準射を作る。これにより部分図式や実現に戻す際の成分をそのまま計算できる。
-/

open CategoryTheory
universe u v w z i j r
noncomputable section
namespace SHIGURE.Transport.Exact.Record

variable {E : Type u} {B : Type v} [Category.{w} E] [Category.{z} B]
  {p : E ⥤ B} {J : Type i} [Category.{j} J] (W : Witnesses.{_,_,r} (Diagram p J))
  {a b c : B} {e : a ≅ b}

/-- 系14.5a の標準同型を記録の射影に沿った持ち上げにする。 -/
def lift (F : FiberLift p e) : FiberLift (projection W) e := by
  let L : ∀ X : (projection W).Fiber a, Σ Y : (projection W).Fiber b,
      {i : X.val ≅ Y.val // (projection W).IsHomLift e.hom i.hom} := by
    rintro ⟨X,h⟩
    subst a
    exact ⟨⟨move X F,rfl⟩,standard X F,IsHomLift.of_fac' _ _ _ rfl rfl
      (by rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]; rfl)⟩
  exact ⟨fun X => (L X).1, fun X => (L X).2.val, fun X => (L X).2.property⟩

variable {W} (X : W.Elements) {d : X.fst.base ≅ b} {f : b ≅ c}
  (F : FiberLift p d) (G : FiberLift p f) (H : FiberLift p (d ≪≫ f))

/-- 記録をその底のファイバーの対象とみなす。 -/
abbrev atBase : (projection W).Fiber X.fst.base := ⟨X,rfl⟩

/-- 成分は証人も含めた記録の標準射の合成である。 -/
theorem comparison_val :
    (((lift W F).comparison (lift W G) (lift W H)).hom.app (atBase X)).val =
      (standard (move X F) G).inv ≫ (standard X F).inv ≫ (standard X H).hom :=
  (lift W F).comparison_val (lift W G) (lift W H) (atBase X)

/-- 恒等比較の成分も証人を含めた標準射の逆である。 -/
theorem identity_val (I : FiberLift p (Iso.refl X.fst.base)) :
    ((lift W I).identityComparison.hom.app (atBase X)).val = (standard X I).inv :=
  (lift W I).identityComparison_val (atBase X)

/-- 任意の位置で、記録の比較射が直接に実現を比較した射を与える。 -/
theorem vertex_comparison (k : J) :
    (Diagram.vertex p k).map
      (((lift W F).comparison (lift W G) (lift W H)).hom.app (atBase X)).val.val =
        ((F.comparison G H).hom.app (X.fst.data.obj k)).val := by
  rw [comparison_val,F.comparison_val]
  rfl

/-- 恒等比較と実現の取り出しも交換する。 -/
theorem vertex_identity (I : FiberLift p (Iso.refl X.fst.base)) (k : J) :
    (Diagram.vertex p k).map ((lift W I).identityComparison.hom.app (atBase X)).val.val =
      (I.identityComparison.hom.app (X.fst.data.obj k)).val := by
  rw [identity_val,I.identityComparison_val]
  rfl

end SHIGURE.Transport.Exact.Record
