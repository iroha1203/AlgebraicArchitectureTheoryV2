import Formal.SHIGURE.Part5.Transport.IntertwiningGroupoid
import Formal.SHIGURE.Part5.Transport.IntertwiningRecovery

/-!
# 構成14.10c　単元の逆元欄と比較不変性

## Implementation notes

定義8.5 の逆元は存在すれば一意だが、組立前は誤った値を記入できる。
構造比較そのものは allFunctor で全て移る。逆元欄も含む規則の表示には、
定義8.1 の比較不変性を各特殊化で満たす最大の部分を使う。
許容部分では追加の制限がないことを、比較の存在を仮定せずに示す。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open PolynomialIndexedBasisReindex PolynomialIndexedMatrixComparisons
open PolynomialTotalTerminals PolynomialIndexedNativeComparisons
namespace Intertwining
variable [Algebra k R] [Algebra k S] [Algebra k U]

variable {D : Input k} {t : Terms D} {x y z : Raw D R}
  {f : Label D R x.index y.index} {g : Label D R y.index z.index}

/-- 生の構造比較のうち、逆元を含む独立な許容判定の成否が各係数代数で一致するもの。 -/
def Corresponds (t : Terms D) (x y : Raw D R) (f : Label D R x.index y.index) : Prop :=
  Matches t x y f ∧ ∀ {A : Type u} [CommRing A] [Algebra k A] (ρ : R →ₐ[k] A),
    valid D (rawMap D ρ x) ↔ valid D (rawMap D ρ y)

/-- 定義8.1 の比較不変性を元の係数で読む。 -/
theorem invariant (h : Corresponds t x y f) : valid D x ↔ valid D y :=
  h.2 (AlgHom.id k R)

/-- 定義8.1 の比較不変性を備えた指定であれば、構造比較を一つも失わない。 -/
theorem corresponds_of_invariant
    (hi : ∀ {A : Type u} [CommRing A] [Algebra k A] {a b : Raw D A}
      {l : Label D A a.index b.index}, Matches t a b l → (valid D a ↔ valid D b))
    (h : Matches t x y f) : Corresponds t x y f :=
  ⟨h,fun ρ => hi (matches_map ρ h)⟩

/-- 許容された二対象の間では構造比較だけで十分である。 -/
theorem corresponds_iff (hx : valid D x) (hy : valid D y) :
    Corresponds t x y f ↔ Matches t x y f :=
  ⟨And.left,fun h => ⟨h,fun ρ => ⟨fun _ => valid_map D ρ hy,fun _ => valid_map D ρ hx⟩⟩⟩

/-- 許容比較からの構成。 -/
theorem corresponds_normal (t : Terms D) {a b : Record D R} (l : a ⟶ b) :
    Corresponds t (underlying a) (underlying b) (normalLabel D l) :=
  (corresponds_iff ((normal D R).symm a).property ((normal D R).symm b).property).mpr
    (matches_normal t l)

/-- 全生記録の比較の恒等。 -/
theorem corresponds_id (c : Coherent t R) (x : Raw D R) :
    Corresponds t x x (Label.identity D R x.index) :=
  ⟨identity c x,fun _ => Iff.rfl⟩

/-- 全生記録の比較の合成。 -/
theorem corresponds_trans (c : Coherent t R) (a : Corresponds t x y f)
    (b : Corresponds t y z g) : Corresponds t x z (f.trans g) :=
  ⟨product c a.1 b.1,fun ρ => (a.2 ρ).trans (b.2 ρ)⟩

/-- 全生記録の比較の逆。 -/
theorem corresponds_symm (a : Corresponds t x y f) : Corresponds t y x f.symm :=
  ⟨matches_symm a.1,fun ρ => (a.2 ρ).symm⟩

/-- 構造の可換式を直接移し、独立な許容性の照合では係数写像を合成する。 -/
theorem corresponds_map (b : R →ₐ[k] S) (h : Corresponds t x y f) :
    Corresponds t (rawMap D b x) (rawMap D b y) (f.map b.toRingHom) :=
  ⟨matches_map b h.1,fun ρ => h.2 (ρ.comp b)⟩


end Intertwining
end SHIGURE.Transport.Constraint
