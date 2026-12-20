import Formal.SHIGURE.Part5.Numbering.NumberValues
import Formal.SHIGURE.Part5.Numbering.NumberMonodromy
import Formal.SHIGURE.Part5.Spectral.SpectrumValues

/-!
# 命題D.9・定理16.32　スペクトル診断の一根の選択

## Implementation notes

原始式から作った特性多項式の積を使い、有限 étale 部分の幾何ファイバーと相異なる固有値を同定する。
この全単射で固定点条件を運ぶ。根スキームの任意の切断の降下を要求せず、本文が指定した部分の
切断に対してのみ選択可能性を述べる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

open SHIGURE.RealizationFamilies
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
  {P : AffineLawPresentation k sig} {rank : sig.SortType → ℕ} {B : Scheme.{u}}
  {b : B ⟶ Spec (CommRingCat.of k)} {L S : Type u} [Finite S]
  {r : L → S → sig.SortType} (t : ∀ l s, Spectral.Unary k sig (r l s) (r l s))
  (E : SchemeRealization P rank b) (l : L) (V : Set S)
  {U Z R : Scheme.{u}} (g : U ⟶ B)
  {a : Z ⟶ RootFamily.scheme B.toSpecΓ (Spectral.polynomial t E l V)}
  {p : Z ⟶ U} (hp : IsPullback a p (Spectral.projection t E l V) g)
  (q : R ⟶ U) [IsFinite q] (i : R ⟶ Z) [IsClosedImmersion i]
  (hi : i ≫ p = q) (hn : IsNilpotent i.ker)
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ U)

/-- 定理16.32 の根集合の同定。任意の基底変更 hp に冪零閉埋め込みを与え、
補題D.6 のモニック性を構成16.31 の積から得る。 -/
def eigenRoots : Fiber x q ≃ Spectral.eigenvalues t E (x ≫ g) l V :=
  (rootValues x p q i hi hn (Spectral.polynomial_monic t E l V)
    (hp.paste_horiz (RootFamily.square B.toSpecΓ _))
    ((Spectral.spec_toChartMap (x ≫ g)).trans (Category.assoc _ _ _))).trans
      (Equiv.setCongr (Spectral.values_polynomial t E (x ≫ g) l V))

variable [Etale q] [ConnectedSpace U] (n : ℕ) (e : Fin n ≃ Fiber x q)

/-- 定理16.32 の固有値集合に対するモノドロミー。列挙は `enumerate` で取れる。 -/
def eigenMonodromy : group q n x e →* Equiv.Perm (Spectral.eigenvalues t E (x ≫ g) l V) where
  toFun γ := (eigenRoots t E l V g hp q i hi hn x).permCongr (monodromy q n x e γ)
  map_one' := by ext y : 1; simp
  map_mul' γ δ := by ext y : 1; simp

omit [ConnectedSpace U] in
/-- 定理16.32 のモノドロミーは対応する幾何点上の作用と可換。 -/
theorem eigenMonodromy_apply (γ : group q n x e) (y : Fiber x q) :
    eigenMonodromy t E l V g hp q i hi hn x n e γ (eigenRoots t E l V g hp q i hi hn x y) =
      eigenRoots t E l V g hp q i hi hn x (monodromy q n x e γ y) := by
  simp [eigenMonodromy]

/-- 定理16.32 後半の固定点判定。連結基底・幾何基点・有限 étale 部分は本文の入力。
相異なる固有値の一つを大域的に選べる条件を命題D.9 の固定点で表す。 -/
theorem spectral_section_iff :
    Nonempty (Section q) ↔
      ∃ μ : Spectral.eigenvalues t E (x ≫ g) l V, ∀ γ : group q n x e,
        eigenMonodromy t E l V g hp q i hi hn x n e γ μ = μ := by
  rw [nonempty_section_iff q n x e]
  let d := eigenRoots t E l V g hp q i hi hn x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨d y, fun γ => (eigenMonodromy_apply t E l V g hp q i hi hn x n e γ y).trans
      (congrArg d (hy γ))⟩
  · rintro ⟨μ, hμ⟩
    obtain ⟨y, rfl⟩ := d.surjective μ
    exact ⟨y, fun γ => d.injective
      ((eigenMonodromy_apply t E l V g hp q i hi hn x n e γ y).symm.trans (hμ γ))⟩

end SHIGURE.Diagnostic.Numbering
