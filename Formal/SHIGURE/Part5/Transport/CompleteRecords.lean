import Formal.SHIGURE.Part5.Transport.CompleteCoordinates

/-!
# 系14.10a　生記録の比較の再添字づけ

## Implementation notes

生記録の比較は構成14.4 の逆対応で元の成分に戻して読む。
任意の対象の間の全ての比較を使い、候補の生成可能性も
許容性も用いず、同じ関手の圏同値を得る。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
namespace Coordinates
variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R)

/-- 対応先の記録間の比較は、それぞれの座標での比較。 -/
instance group : Groupoid.{w} (C.target.Data S.outputType) :=
  inferInstanceAs (Groupoid (InducedCategory _ (C.t S.outputType).symm))

/-- 逆対応で比較を読む関手。 -/
def restore : C.target.Data S.outputType ⥤ R.Data S.outputType :=
  inducedFunctor (C.t S.outputType).symm

/-- 逆対応は比較に充満忠実で全ての対象に届く。 -/
theorem restore_equivalence : C.restore.IsEquivalence := by
  let f := inducedFunctor (C.t S.outputType).symm
  letI : f.EssSurj := ⟨fun x => ⟨C.t S.outputType x,
    ⟨eqToIso ((C.t S.outputType).symm_apply_apply x)⟩⟩⟩
  exact (inferInstance : f.IsEquivalence)

/-- 逆対応後の成分をもとの記録と同定する。 -/
theorem back (x : R.Data S.outputType) :
    C.restore.obj (C.forward.onData S.outputType x) = x :=
  (C.t S.outputType).symm_apply_apply x

/-- 逆対応で比較の等式を確認できる。 -/
theorem restore_injective {x y : C.target.Data S.outputType} {f g : x ⟶ y}
    (h : C.restore.map f = C.restore.map g) : f = g := by
  letI := C.restore_equivalence
  exact C.restore.map_injective h

/-- 元の比較をその両側の標準同定で共役する。 -/
def arrows : Comparisons C.forward where
  send {x y} f := ⟨eqToHom (C.back x) ≫ f ≫ eqToHom (C.back y).symm⟩
  identity x := by
    apply C.restore_injective
    change eqToHom (C.back x) ≫ 𝟙 x ≫ eqToHom (C.back x).symm = 𝟙 _
    simp
  composition {x y z} f g := by
    apply C.restore_injective
    change eqToHom (C.back x) ≫ (f ≫ g) ≫ eqToHom (C.back z).symm =
      (eqToHom (C.back x) ≫ f ≫ eqToHom (C.back y).symm) ≫
        eqToHom (C.back y) ≫ g ≫ eqToHom (C.back z).symm
    simp

/-- 全ての比較に自然な往復の同定。 -/
def returnIso : C.arrows.raw ⋙ C.restore ≅ 𝟭 _ :=
  NatIso.ofComponents (fun x => eqToIso (C.back x)) (by
    intro x y f
    change (eqToHom (C.back x) ≫ f ≫ eqToHom (C.back y).symm) ≫ eqToHom (C.back y) =
      eqToHom (C.back x) ≫ f
    simp)

/-- 設定14.9(1) に使う記録全体の関手の同値性。 -/
theorem raw_equivalence : C.arrows.raw.IsEquivalence := by
  letI := C.restore_equivalence
  letI : (C.arrows.raw ⋙ C.restore).IsEquivalence :=
    Functor.isEquivalence_of_iso C.returnIso.symm
  exact Functor.isEquivalence_of_comp_right _ C.restore

end Coordinates
end SHIGURE.Transport.Solution.Complete
