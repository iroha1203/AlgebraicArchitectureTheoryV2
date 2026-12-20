import Formal.SHIGURE.Part5.Numbering.NumberPoint
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# 命題D.9・定理16.32　根を並べるための相対直積

## Implementation notes

命題D.9 の番号付け被覆を切り出す母体は、重複を許す根の列を表す。
mathlib の `Over U` で空積を恒等射、次の積を引き戻しで実現する。
この表示なら有限性と étale 性を基底変更と合成から個別に示せる。
有限 étale 射の部分圏の積を使う場合に必要となる忘却関手の極限保存を介さず、
幾何基点も含めて任意の試験射に対する普遍性を示す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T : Scheme.{u}} (q : R ⟶ U)

/-- 命題D.9 の相対直積とその構造射を同時に作る。任意の基底射に適用できる。 -/
private def powerOver : ℕ → Over U
  | 0 => Over.mk (𝟙 U)
  | n + 1 => Over.mk (pullback.snd q (powerOver n).hom ≫ (powerOver n).hom)

/-- 命題D.9 の根の列のスキーム。列長が零のときは基底自身を取る。 -/
def power (n : ℕ) : Scheme.{u} := (powerOver q n).left

/-- 命題D.9 の相対直積から共通の基底への射。 -/
def projection (n : ℕ) : power q n ⟶ U := (powerOver q n).hom

/-- 命題D.9 の第 `i` 根を取り出す座標射。列長に正値性を仮定しない。 -/
def coordinate : (n : ℕ) → Fin n → (power q n ⟶ R)
  | 0 => Fin.elim0
  | n + 1 => Fin.cases (pullback.fst q (projection q n))
      (fun i => pullback.snd q (projection q n) ≫ coordinate n i)

/-- 命題D.9 の各座標が基底を保つことを示す `coordinate` の API。 -/
theorem coordinate_projection (n : ℕ) (i : Fin n) :
    coordinate q n i ≫ q = projection q n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact pullback.condition (f := q) (g := projection q n)
    | succ i =>
      change (pullback.snd q (projection q n) ≫ coordinate q n i) ≫ q =
        pullback.snd q (projection q n) ≫ projection q n
      rw [Category.assoc, ih]

/-- 命題D.9 の有限性を相対直積に伝える。入力の有限性だけを使う。 -/
instance isFinite_projection (n : ℕ) [IsFinite q] : IsFinite (projection q n) := by
  induction n with
  | zero => exact inferInstanceAs (IsFinite (𝟙 U))
  | succ n ih =>
    exact inferInstanceAs (IsFinite (pullback.snd q (projection q n) ≫ projection q n))

/-- 命題D.9 の étale 性を相対直積に伝える。入力の étale 性だけを使う。 -/
instance etale_projection (n : ℕ) [Etale q] : Etale (projection q n) := by
  induction n with
  | zero => exact inferInstanceAs (Etale (𝟙 U))
  | succ n ih =>
    exact inferInstanceAs (Etale (pullback.snd q (projection q n) ≫ projection q n))

variable (n : ℕ) (x : T ⟶ U) (a : Fin n → (T ⟶ R)) (h : ∀ i, a i ≫ q = x)

/-- 命題D.9 の相対直積への射の存在。共通の基底射を持つ列を引き戻しに通す。 -/
private theorem exists_lift (h : ∀ i, a i ≫ q = x) :
    ∃ f : T ⟶ power q n, f ≫ projection q n = x ∧ ∀ i, f ≫ coordinate q n i = a i := by
  induction n with
  | zero => exact ⟨x, Category.comp_id _, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f, hf, hc⟩ := ih (fun i => a i.succ) (fun i => h i.succ)
    have w : a 0 ≫ q = f ≫ projection q n := (h 0).trans hf.symm
    refine ⟨pullback.lift (a 0) f w, ?_, ?_⟩
    · exact (pullback.lift_snd_assoc _ _ w (projection q n)).trans hf
    · intro i
      cases i using Fin.cases with
      | zero => exact pullback.lift_fst _ _ w
      | succ i => exact (pullback.lift_snd_assoc _ _ w (coordinate q n i)).trans (hc i)

/-- 命題D.9 の `power` の普遍射。各座標が試験射 `x` の上にある列に適用する。 -/
def lift : T ⟶ power q n := (exists_lift q n x a h).choose

/-- 命題D.9 の共通の基底射を `lift` から復元する。空列にも適用できる。 -/
theorem lift_projection : lift q n x a h ≫ projection q n = x :=
  (exists_lift q n x a h).choose_spec.1

/-- 命題D.9 の `lift` の第 `i` 座標は、与えた列の第 `i` 項。 -/
theorem lift_coordinate (i : Fin n) : lift q n x a h ≫ coordinate q n i = a i :=
  (exists_lift q n x a h).choose_spec.2 i

/-- 命題D.9 の `power` の普遍射の一意性。空積の場合も含めるため基底射を比較する。 -/
theorem hom_ext {f g : T ⟶ power q n} (hp : f ≫ projection q n = g ≫ projection q n)
    (hc : ∀ i, f ≫ coordinate q n i = g ≫ coordinate q n i) : f = g := by
  induction n with
  | zero =>
    exact (Category.comp_id f).symm.trans (hp.trans (Category.comp_id g))
  | succ n ih =>
    apply pullback.hom_ext (f := q) (g := projection q n)
    · exact hc 0
    · apply ih
      · rw [Category.assoc, Category.assoc]
        exact hp
      · intro i
        rw [Category.assoc, Category.assoc]
        exact hc i.succ

end SHIGURE.Diagnostic.Numbering
