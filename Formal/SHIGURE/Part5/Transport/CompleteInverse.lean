import Formal.SHIGURE.Part5.Transport.CompleteRelations

/-!
# 系14.10a　自由比較語の逆対応

## Implementation notes

構成14.4 の逆対応は候補の添字を戻す。輸送先の比較生成元は既に
この添字で定義されるので、名前はそのまま使う。意味の評価では異なる
比較語が一致し得るため、生成元上の往復を自由 groupoid に延長する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.Coordinates

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R) (G : RuleComparisonGraph.{u,v,w,z} R)

/-- 系14.10a の逆対応を定義8.1 の比較生成元に適用する。 -/
def inverseEdges : RuleComparisonMap C.backward (C.graph G) G where
  onGenerator g := g

/-- 記号の往復が添字の変更だけなら、逆記号を含む全比較語も元に戻る。 -/
private theorem free_roundtrip {V W : Type*} [Quiver V] [Quiver W]
    (F : V ⥤q W) (B : W ⥤q V) (obj : ∀ x, B.obj (F.obj x) = x)
    (edge : ∀ {x y : V} (g : x ⟶ y), B.map (F.map g) ≍ g) :
    Quiver.freeGroupoidFunctor F ⋙ Quiver.freeGroupoidFunctor B = 𝟭 _ := by
  have h : F ⋙q B = Prefunctor.id V := by
    refine Prefunctor.ext' obj ?_
    intro x y g
    exact eq_of_heq ((edge g).trans (Quiver.homOfEq_heq (obj x).symm (obj y).symm g).symm)
  rw [← Quiver.freeGroupoidFunctor_comp, h, Quiver.freeGroupoidFunctor_id]

/-- 系14.10a の比較語の往復。元の表示における候補と全ての語が戻る。 -/
theorem free_back :
    (C.edges G).freeFunctor ⋙ (C.inverseEdges G).freeFunctor = 𝟭 _ := by
  refine free_roundtrip (C.edges G).prefunctor (C.inverseEdges G).prefunctor
    (fun x => RuleVertex.ext (C.back_candidate x.candidate)) ?_
  intro x y g
  exact cast_heq (congrArg₂ G.Edge (C.back_candidate x.candidate).symm
    (C.back_candidate y.candidate).symm) g

/-- 系14.10a の比較語の逆順の往復。輸送先の任意の語に適用できる。 -/
theorem free_forth :
    (C.inverseEdges G).freeFunctor ⋙ (C.edges G).freeFunctor = 𝟭 _ := by
  refine free_roundtrip (C.inverseEdges G).prefunctor (C.edges G).prefunctor
    (fun x => RuleVertex.ext (C.forth_candidate x.candidate)) ?_
  intro x y g
  exact cast_heq (congrArg₂ G.Edge (C.back_candidate (C.backward.candidate x.candidate)).symm
    (C.back_candidate (C.backward.candidate y.candidate)).symm) g

/-- 系14.10a の逆対応で比較生成元の意味も元に戻る。命題8.2 の
`freeEvaluation_transport` に渡せば全比較語の評価と可換になる。 -/
theorem inverse_sound :
    GeneratorTransportSound (C.inverseEdges G) C.restore (fun _ => rfl) := by
  intro x y g
  let a := C.backward.candidate x
  let b := C.backward.candidate y
  let h := G.meaning (e := a) (f := b) g
  have back_map : C.restore.map (C.arrows.raw.map h) =
      eqToHom (C.back a.eval) ≫ h ≫ eqToHom (C.back b.eval).symm := rfl
  change C.restore.map (eqToHom (C.restored x).symm ≫ C.arrows.raw.map h ≫
    eqToHom (C.restored y)) ≫ _ = _ ≫ h
  rw [C.restore.map_comp, C.restore.map_comp, back_map]
  simp [eqToHom_map]

end SHIGURE.Transport.Solution.Complete.Coordinates
