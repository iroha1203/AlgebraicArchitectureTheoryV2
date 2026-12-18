import Formal.SHIGURE.Part5.Transport.GlobalMatch
import Formal.SHIGURE.Part5.Transport.GlobalLift

/-!
# 構成14.4　指定した値表示と係数の一致

## Implementation notes

標準の読み取りの同型に、実現に指定した底と許可理論の底の同定を合成する。
係数担体では等式による同型だけを使う。この二つを同時に固定することで、
選んだテストで検出できない係数の変更も除外する。
-/

open CategoryTheory Opposite
universe u v w j h c d z
noncomputable section
namespace SHIGURE.Transport.Exact.Row

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {r : J ⥤ Base K} {M : Jᵒᵖ ⥤ Cat.{w,v}} {T : Type z}
  {C : Type c} [Category.{d} C]
  {F : T → C ⥤ Type u} {D : T → Row r M} {G : Carrier M (I → C)}
  (A : Match F D G) (t : T) (N : I → C)

/-- 底の指定値と固定した元の係数族を組にする。 -/
abbrev specified (r : J ⥤ Base K) (N : I → C) : J ⥤ Values I × (I → C) :=
  (r ⋙ Values.prescribed K).prod' ((CategoryTheory.Functor.const J).obj N)

/-- 各実現に与えられた二つの同定を、底を読む関手の自然同型にする。 -/
def Match.agreement : A.actual t N ⋙ Tested.probe I F t ≅
    (D t).fixedProjection G N ⋙ specified r N := by
  refine NatIso.ofComponents (fun X =>
    (X.val.data.frame ≪≫ (Values.prescribed K).mapIso (eqToIso X.val.prescribed)).prod
      (eqToIso ((A.coeff X.val.data.obj).trans X.property))) ?_
  intro X Y f
  apply CategoryTheory.Prod.hom_ext
  · change (D t).evaluation.display.values.map f.val.arrow.map ≫
      Y.val.data.frame.hom ≫ (Values.prescribed K).map (eqToHom Y.val.prescribed) =
      (X.val.data.frame.hom ≫ (Values.prescribed K).map (eqToHom X.val.prescribed)) ≫
        (Values.prescribed K).map (r.map ((forget M).map f.val.arrow.map))
    rw [← Category.assoc,f.val.arrow.square,Category.assoc,← CategoryTheory.Functor.map_comp,
      f.val.square,CategoryTheory.Functor.map_comp,Category.assoc]
  · change (ValueFamily.coefficients I C).map (A.output.total.map f.val.arrow.map) ≫
      eqToHom ((A.coeff Y.val.data.obj).trans Y.property) =
      eqToHom ((A.coeff X.val.data.obj).trans X.property) ≫ 𝟙 _
    rw [← eqToHom_trans (A.coeff Y.val.data.obj) Y.property,← Category.assoc,A.scalar,(D t).identity_on_carrier G f,
      Category.assoc,eqToHom_trans,eqToHom_trans,Category.comp_id]

/-- 許可圏で与えた層全体の値と指定テストの整合を実現側に移す。 -/
def Match.binding (O : J ⥤ Tested I F) (s : O ⋙ Tested.probe I F t = specified r N) :
    A.actual t N ⋙ Tested.probe I F t ≅ ((D t).fixedProjection G N ⋙ O) ⋙ Tested.probe I F t :=
  A.agreement t N ≪≫ eqToIso (congrArg (fun P => (D t).fixedProjection G N ⋙ P) s.symm)

end SHIGURE.Transport.Exact.Row
