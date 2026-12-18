import Formal.SHIGURE.Part5.Transport.TensorClauseTheory

/-!
# 定理14.2　一段の逐次代入とグラフによる交換の比較

## Implementation notes

一段の解釈を評価した両端の関手を明示してから交換の射を比較する。
元の機能性と指定した係数に関する仮定は分けて受け取り、変更先の機能性を
元のグラフから再び導く。これにより逐次代入の評価に使った証明の選択に依存しない。
-/

open CategoryTheory
universe u v w
noncomputable section
namespace SHIGURE.Transport.TensorClause.TheoryPath
open TensorDomainStructure

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {S T : Signature.{u}}
  {C : Type v} [Category.{w} C] {i : SemanticChanges.TensorTheory.Substitution k S T}
  (d : Translation i) (F : Source k R C T)
  (hu : ∀ a p, Function.Injective (project ((d.graph p).eval (F.val.obj a))))
  (hm : ∀ a p, Function.Injective ((d.domain (F.val.obj a) p).subtype.baseChange R))
  (hg : ∀ a p, (d.graph p).Compatible R (F.val.obj a))
  (hr : ∀ a r, (d.rel r).Compatible R (F.val.obj a))

/-- 逐次代入の検査が返す一段の関手を取り出す。 -/
theorem step_source :
    extend (((step d).checked F).get ⟨hu,hm,hg,hr⟩) =
      extendTensorDiagramAt R (d.pullback F.val hu) hm := rfl

/-- 変更先で値グラフを再評価して得る一段の関手を取り出す。 -/
theorem step_target :
    (((step d).change (algebraMap k R)).eval (extend F)).get
        ((step d).square F ⟨hu,hm,hg,hr⟩).fst =
      (d.change (algebraMap k R)).pullback (extendTensorDiagramAt R F.val F.property)
        (fun a => d.changed_unique R (F.val.obj a) (F.property a) (hu a) (hm a) (hg a)) := rfl

/-- 関手の同定による交換射を、始域と終域の同定に沿って比較する。 -/
private theorem compare_transport {D : Type*} [Category D] {A B X Y : D}
    (p : A = B) (q : X = Y) (f : A = X) (g : B = Y) :
    (eqToIso p).hom ≫ eqToHom g = eqToHom f ≫ (eqToIso q).hom := by
  simp only [eqToIso.hom, eqToHom_trans]

/-- 定理14.2。一段の交換は関係と部分操作を再評価する自然同型の射に一致する。 -/
theorem interchange_step :
    ((step d).interchange F ⟨hu,hm,hg,hr⟩).hom ≫ eqToHom (step_target d F hu hm hg hr) =
      eqToHom (step_source d F hu hm hg hr) ≫ (d.interchange R F.val F.property hu hm hg hr).hom :=
  compare_transport ((step d).square F ⟨hu,hm,hg,hr⟩).snd.symm
    (d.functor_square R F.val F.property hu hm hg hr)
    (step_source d F hu hm hg hr) (step_target d F hu hm hg hr)

end SHIGURE.Transport.TensorClause.TheoryPath
