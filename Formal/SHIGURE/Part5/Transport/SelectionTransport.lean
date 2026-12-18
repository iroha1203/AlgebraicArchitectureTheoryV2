import Formal.SHIGURE.Part5.Transport.AtomGraph
import Formal.SHIGURE.Part5.Transport.ObservedInterchange

/-!
# 定理14.2　実現の比較の後で選択した記録を読む

## Implementation notes

比較先の実現で reading を指定し、比較元で対応する組を逆像として取る。
reading のさらに先にあるモデルだけに第2章の翻訳を使う。複製の一般の
テスト上で切断集合が Law のモデルになると仮定する必要はない。
-/

universe u v w x
open CategoryTheory
namespace SHIGURE.Transport

variable {a b : Reading.{u,v,w,x}} {A : Structure a.presentation.signature}
  (e : A ≅ a.structureData) (c : ReadingComparison a b) (s : Selection a)

/-- 実現の比較を状態射の前に合成し、翻訳先での関係と項のグラフを読む。 -/
theorem selected_fact (z : s.facts) :
    mapEvaluationAtom c.interpretation (c.state.comp e.hom)
      (StructureMap.mapAtom e.inv z.val) = readAtom c s z := by
  have back : StructureMap.mapAtom e.hom (StructureMap.mapAtom e.inv z.val) = z.val :=
    ConcreteCategory.congr_hom (((evaluationAtoms _).mapIso e).inv_hom_id) z.val
  refine Eq.trans ?_ (congrArg (mapEvaluationAtom c.interpretation c.state) back)
  generalize StructureMap.mapAtom e.inv z.val = z'
  cases z' <;> rfl

/-- 選んだ入力に比較と reading の状態射を順に作用させ、値をさらに変更する。 -/
theorem selected_input {O : Type u} (v : b.observation.Output → O) (z : s.inputs) :
    let y := fun j => e.inv.onSort (a.observation.product.sort j) (z.val j)
    v (b.observation.read (c.contexts.mapValues (c.state.comp e.hom).onSort y)) =
      v (c.value (a.observation.read z.val)) := by
  intro y
  have h : (fun j => e.hom.onSort (a.observation.product.sort j) (y j)) = z.val :=
    funext fun j => (Structure.isoComponent e _).apply_symm_apply (z.val j)
  exact (congrArg (fun x => v (b.observation.read (c.contexts.mapValues c.state.onSort x))) h).trans
    (congrArg v (c.commutes z.val))

/-- 選択した Law の同じ側を、比較元の対応する入力から翻訳先へ送る。 -/
theorem selected_law (l : s.laws) :
    let p := LawSide.formula (a.presentation.laws.statement l.val.name) l.val.side
    let y := l.val.args.map e.inv.onSort
    p.Holds A y →
      (c.interpretation.translation.formula p).Holds b.structureData
        (c.interpretation.mapStates (c.state.comp e.hom) y) := by
  intro p y h
  exact (c.interpretation.pullback_formula_iff _ c.targetModel p _).mp
    ((c.state.comp e.hom).holds_map p y h)

/-- 逆向きの比較で取り出した証人も同じ式を満たす。 -/
def previousWitness {Γ : List a.presentation.signature.SortType}
    {t : a.presentation.signature.SortType} {p : Formula a.presentation.signature (t :: Γ)}
    {z : Assignment a.structureData.carrier Γ} (d : Witness a.structureData p z) :
    Witness A p (z.map e.inv.onSort) where
  value := e.inv.onSort _ d.value
  valid := by
    have h := e.inv.holds_map p _ d.valid
    rwa [Assignment.map_cons] at h

/-- 記録した証人は二つの射を経ても同じ値になり、その値で翻訳式の本体が成立する。 -/
theorem selected_witness {Γ : List a.presentation.signature.SortType}
    {t : a.presentation.signature.SortType} {p : Formula a.presentation.signature (t :: Γ)}
    {z : Assignment a.structureData.carrier Γ} (d : Witness a.structureData p z) :
    let y := (c.state.comp e.hom).onSort t (previousWitness e d).value
    y = (sendWitness c d).value ∧
      (c.interpretation.translation.formula p).Holds b.structureData
        (Assignment.cons y (c.interpretation.mapStates c.state z)) := by
  intro y
  have h : y = (sendWitness c d).value :=
    congrArg (c.state.onSort t) ((Structure.isoComponent e t).apply_symm_apply d.value)
  exact ⟨h, h.symm ▸ (sendWitness c d).valid⟩

/-- reading が参照する署名と対象を指定する。型の輸送を一度ここで行い、
三方式の同型を同じ selected_fact・selected_input・selected_law・selected_witness に渡せる。 -/
def readingIso (r : Reading.{u,v,w,x}) {S : Signature.{u}} {X Y : Structure S}
    (d : X ≅ Y) (p : S = r.presentation.signature) (h : HEq Y r.structureData) :
    (p ▸ X : Structure r.presentation.signature) ≅ r.structureData := by
  subst S
  exact d ≪≫ eqToIso (eq_of_heq h)

end SHIGURE.Transport
