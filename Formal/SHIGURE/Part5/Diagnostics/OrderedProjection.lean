import Formal.SHIGURE.Part5.Diagnostics.OrderedReading

/-!
# 構成16.2a　所属列を含む reading の粗視化

## Implementation notes

細側で実現した三つ組の第一・第三成分に写像を適用し、第二成分の Law 値を保つ。
同じ Source が粗側でも三つ組を実現するので、代表元を選ぶ必要がない。
所属列を取り出す写像を引数に取り、三段階細分での射影も同じ構成で扱う。
-/

universe w x y z y' z' y'' z''
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {S L : Type w} {W : L → Type x} (D : ReadingData S L W)
  {R : Type y} {B : Type z} {R' : Type y'} {B' : Type z'} {R'' : Type y''} {B'' : Type z''}
  (r : S → R) (b : S → B) (p : R → R') (g : B → B')

/-- 構成16.2a の粗視化。指定式の評価を共通にし、原始観測の写像と所属情報の
射影に任意の関数を許して、細側の実現像から粗側の実現像に送る。 -/
def project (t : Set.range (raw D r b)) : Set.range (raw D (p ∘ r) (g ∘ b)) :=
  ⟨(p t.val.1, t.val.2.1, g t.val.2.2), by
    obtain ⟨s, hs⟩ := t.property
    exact ⟨s, congrArg (fun y => (p y.1, y.2.1, g y.2.2)) hs⟩⟩

/-- 構成16.2a の `project` の成分公式。原始観測と所属情報だけを写し、
全ての指定式の評価をそのまま読み出せる。 -/
theorem project_val (t : Set.range (raw D r b)) :
    (project D r b p g t).val = (p t.val.1, t.val.2.1, g t.val.2.2) := rfl

/-- 構成16.2a の原始観測と所属列から作った二つの `read` は、
命題16.2 の粗視化等式を満たす。 -/
theorem read_project :
    read D (p ∘ r) (g ∘ b) = project D r b p g ∘ read D r b := rfl

/-- 構成16.2a の `project` は、粗側の `read` が実現像を値域とするため全射となる。 -/
theorem project_surjective : Function.Surjective (project D r b p g) :=
  coarsen_surjective (onto D (p ∘ r) (g ∘ b)) (read_project D r b p g)

/-- 構成16.2a で原始観測と所属列をともに保つとき、`project` は命題16.2 の恒等粗視化となる。 -/
theorem project_id : project D r b id id = id := rfl

/-- 構成16.2a の三段階細分で、原始観測と所属情報の二段の写像から得た
直接の `project` は命題16.2 の粗視化の合成と一致する。 -/
theorem project_comp (p' : R' → R'') (g' : B' → B'') :
    project D r b (p' ∘ p) (g' ∘ g) =
      project D (p ∘ r) (g ∘ b) p' g' ∘ project D r b p g := rfl

end SHIGURE.Diagnostic.Refinement
