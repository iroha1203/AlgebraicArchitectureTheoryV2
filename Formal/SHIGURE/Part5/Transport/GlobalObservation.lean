import Formal.SHIGURE.Part5.Transport.GlobalTransport

/-!
# 構成14.4　同じ実現射による全テストの量と指定事実の輸送

## Implementation notes

元の値対象での可換式を各テストで評価する。指定入力を持つテストだけでなく
任意のテストで量の入力を動かし、底射に伴う同じ値写像で出力を読む。
-/

open CategoryTheory Opposite
universe u v w j h c d z
noncomputable section
namespace SHIGURE.Transport.Exact.Row.Match

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {r : J ⥤ Base K} {M : Jᵒᵖ ⥤ Cat.{w,v}} {T : Type z}
  {C : Type c} [Category.{d} C]
  {F : T → C ⥤ Type u} {D : T → Row r M} {G : Carrier M (I → C)}
  {A : Match F D G} {t : T} {N : I → C}
  {O : J ⥤ Tested I F} {s : O ⋙ Tested.probe I F t = specified r N}
  {X Y : Framed _ _ _ _ (A.binding t N O s)} (f : X ⟶ Y)

/-- 元の層または加群層の射における可換式。 -/
theorem global_square :
    A.output.total.map f.arrow.val.arrow.map ≫ Y.frame.hom.arrow =
      X.frame.hom.arrow ≫ (O.map ((A.projection t N O s).map f)).arrow :=
  congrArg Tested.Hom.arrow f.square

/-- 元の可換式を同じ実現の任意のテストで読む。 -/
theorem test_square (u : T) :
    (D u).evaluation.display.values.map f.arrow.val.arrow.map ≫ Y.frame.hom.read u =
      X.frame.hom.read u ≫ (O.map ((A.projection t N O s).map f)).read u :=
  congrArg (fun g => g.read u) f.square

/-- 各テストで量の出力を底の指定値に移す。 -/
def observe (Z : Framed _ _ _ _ (A.binding t N O s)) (u : T)
    (q : (r.obj Z.obj.val.data.obj.base).lang.P.signature.Quantity)
    (x : Assignment ((D u).data Z.obj.val.data.obj).carrier
      ((r.obj Z.obj.val.data.obj.base).lang.P.signature.quantityArity q).inputs) :
    Values.Point ((O.obj ((A.projection t N O s).obj Z)).data u) :=
  Values.point (Z.frame.hom.read u) (Native.quantityPoint
    ((D u).evaluation.functor.obj Z.obj.val.data.obj) q x)

/-- 全テストの入力の写像と底の値写像を用いた量の可換性。 -/
theorem observe_map (u : T)
    (q : (r.obj X.obj.val.data.obj.base).lang.P.signature.Quantity)
    (x : Assignment ((D u).data X.obj.val.data.obj).carrier
      ((r.obj X.obj.val.data.obj.base).lang.P.signature.quantityArity q).inputs) :
    let g := (D u).evaluation.functor.map f.arrow.val.arrow.map
    observe Y u (g.lang.names.onQuantity q)
      (Native.mapInputs g x (congrArg Arity.inputs (g.lang.names.quantityArity q))) =
      Values.point ((O.map ((A.projection t N O s).map f)).read u) (observe X u q x) := by
  dsimp only [observe]
  rw [← Native.quantityPoint_map,← Values.point_comp,← Values.point_comp]
  exact congrArg (fun a => Values.point a (Native.quantityPoint
    ((D u).evaluation.functor.obj X.obj.val.data.obj) q x)) (test_square f u)

/-- 指定された Atom は、量の値を送るのと同一の射で入力と値ごと送られる。 -/
theorem atom_map (i : X.obj.val.data.base.lang.Index) :
    Native.mapFact ((D t).evaluation.functor.map f.arrow.val.arrow.map)
      (X.obj.val.data.atom i) =
      Y.obj.val.data.atom (f.arrow.val.arrow.base.lang.index i) :=
  (D t).evaluation.observation_fact f.arrow.val i

end SHIGURE.Transport.Exact.Row.Match
