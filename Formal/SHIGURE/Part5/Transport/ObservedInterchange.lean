import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily
import Formal.SHIGURE.Part5.Transport.Observation

/-!
# 定理14.2　意味圏での比較から観測された事実への作用

## Implementation notes

第1章の評価 Atom は型付き入力や部分操作の定義域への所属を含む。
関手として取り出しておくと、第7章の交換同型の自然性を、指定された
個々の事実に適用できる。追加の観測の値域変更は状態の写像と区別する。
-/

universe u b j bh jh ch c
open CategoryTheory
namespace SHIGURE.Transport
open SemanticChanges

/-- 各構造から全ての評価事実を取り出し、入力組と値を構造保存射で送る。 -/
def evaluationAtoms (sig : Signature.{u}) : Structure sig ⥤ Type u where
  obj A := EvaluationAtom A
  map f := asHom (StructureMap.mapAtom f)
  map_id _ := by
    ext a
    cases a <;> rfl
  map_comp _ _ := by
    ext a
    cases a <;> rfl

variable {B : Type b} {J : Type j} [Category.{bh} B] [Category.{jh} J]
  (F : CoefficientTheoryFamily.{b,j,bh,jh,ch,c} B J)
  {R S : B} (f : R ⟶ S) {P Q : J} (i : P ⟶ Q)
  {sig : Signature.{u}} (V : F.fiber S P ⥤ Structure sig)

/-- 性質を満たす事実だけが対象なので、逆向きにも各入力の所属が保証される。 -/
def interchangeAtoms :
    (F.theoryPullback R i ⋙ F.coefficientChange f P) ⋙ V ⋙ evaluationAtoms sig ≅
      (F.coefficientChange f Q ⋙ F.theoryPullback S i) ⋙ V ⋙ evaluationAtoms sig :=
  Functor.isoWhiskerRight (F.interchange f i) (V ⋙ evaluationAtoms sig)

/-- 指定された入力・値を二つの経路で送ると、同じ事実を得る。 -/
theorem send_fact {A D : F.fiber R Q} (h : A ⟶ D)
    (a : EvaluationAtom (V.obj ((F.coefficientChange f P).obj ((F.theoryPullback R i).obj A)))) :
    (interchangeAtoms F f i V).hom.app D
      (StructureMap.mapAtom (V.map ((F.coefficientChange f P).map
        ((F.theoryPullback R i).map h))) a) =
      StructureMap.mapAtom (V.map ((F.theoryPullback S i).map
        ((F.coefficientChange f Q).map h))) ((interchangeAtoms F f i V).hom.app A a) :=
  ConcreteCategory.congr_hom ((interchangeAtoms F f i V).hom.naturality h) a

/-- 交換後に記録した原始事実を逆比較に通せば、宣言名も入力も元に戻る。 -/
theorem recover_fact (A : F.fiber R Q)
    (a : EvaluationAtom (V.obj ((F.coefficientChange f P).obj ((F.theoryPullback R i).obj A)))) :
    (interchangeAtoms F f i V).inv.app A
      ((interchangeAtoms F f i V).hom.app A a) = a :=
  ConcreteCategory.congr_hom ((interchangeAtoms F f i V).hom_inv_id_app A) a

end SHIGURE.Transport
