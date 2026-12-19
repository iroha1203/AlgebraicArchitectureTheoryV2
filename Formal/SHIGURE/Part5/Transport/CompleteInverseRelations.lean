import Formal.SHIGURE.Part5.Transport.CompleteInverse

/-!
# 系14.10a　指定関係の逆対応と構文の比較射

## Implementation notes

自由比較語の関手の等式で両辺と両端を同時に戻す。商での等式からは
元の指定関係を取り出せないため、まず指定関係そのものの保存・反映を示し、
その後に定義8.1 の商へ降ろす。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.Coordinates

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R) (P : RulePresentation.{u,v,w,z} R)

/-- 自由比較語の往復等式で指定関係の両端も含めて書き換える補題。 -/
private theorem relation_roundtrip {D : Type*} [Category D] (r : HomRel D)
    {F : D ⥤ D} (ret : F = 𝟭 _) {x y : D} (f g : x ⟶ y) :
    r (F.map f) (F.map g) ↔ r f g := by
  subst F
  rfl

/-- 系14.10a の輸送先で指定された関係式を逆対応で読み取る。 -/
theorem image_relation_inverse_iff {x y : FreeRuleGroupoid (C.graph P.graph)} (f g : x ⟶ y) :
    C.ImageRelation P f g ↔ P.relation ((C.inverseEdges P.graph).freeFunctor.map f)
      ((C.inverseEdges P.graph).freeFunctor.map g) := by
  constructor
  · intro h
    cases h with
    | @image x y a b hab =>
      exact (relation_roundtrip P.relation (C.free_back P.graph) a b).mpr hab
  · intro h
    exact (relation_roundtrip (C.syntaxData P).relation (C.free_forth P.graph) f g).mp
      (ImageRelation.image (C := C) (P := P) h)

/-- 系14.10a の指定関係の保存と反映。合成による閉包を取る前に成り立つ。 -/
theorem image_relation_iff {x y : FreeRuleGroupoid P.graph} (f g : x ⟶ y) :
    C.ImageRelation P ((C.edges P.graph).freeFunctor.map f)
      ((C.edges P.graph).freeFunctor.map g) ↔ P.relation f g :=
  (C.image_relation_inverse_iff P _ _).trans
    (relation_roundtrip P.relation (C.free_back P.graph) f g)

/-- 逆対応も定義8.1 の構文の商に降りる。 -/
theorem inverse_relations :
    PreservesRuleRelations (C.syntaxData P) P (C.inverseEdges P.graph) :=
  fun _ _ f g h => CategoryTheory.Quotient.sound P.relation
    ((C.image_relation_inverse_iff P f g).mp h)

/-- 系14.10a の構文の比較射の往復。指定関係を課した後の全ての射に及ぶ。 -/
theorem syntax_back :
    syntaxTransport P (C.syntaxData P) (C.edges P.graph) (C.relations P) ⋙
      syntaxTransport (C.syntaxData P) P (C.inverseEdges P.graph) (C.inverse_relations P) =
        𝟭 _ := by
  apply CategoryTheory.Quotient.lift_unique' P.relation
  change ((C.edges P.graph).freeFunctor ⋙ (C.inverseEdges P.graph).freeFunctor) ⋙
    CategoryTheory.Quotient.functor P.relation = CategoryTheory.Quotient.functor P.relation
  exact congrArg (fun F => F ⋙ CategoryTheory.Quotient.functor P.relation) (C.free_back P.graph)

/-- 系14.10a の輸送先の構文の比較射も逆対応を経て元に戻る。 -/
theorem syntax_forth :
    syntaxTransport (C.syntaxData P) P (C.inverseEdges P.graph) (C.inverse_relations P) ⋙
      syntaxTransport P (C.syntaxData P) (C.edges P.graph) (C.relations P) = 𝟭 _ := by
  apply CategoryTheory.Quotient.lift_unique' (C.syntaxData P).relation
  change ((C.inverseEdges P.graph).freeFunctor ⋙ (C.edges P.graph).freeFunctor) ⋙
    CategoryTheory.Quotient.functor (C.syntaxData P).relation =
      CategoryTheory.Quotient.functor (C.syntaxData P).relation
  exact congrArg (fun F => F ⋙ CategoryTheory.Quotient.functor (C.syntaxData P).relation)
    (C.free_forth P.graph)

end SHIGURE.Transport.Solution.Complete.Coordinates
