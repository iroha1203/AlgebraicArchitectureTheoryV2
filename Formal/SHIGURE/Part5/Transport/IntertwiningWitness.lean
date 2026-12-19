import Formal.SHIGURE.Part5.Transport.IntertwiningGroupoid
import Formal.SHIGURE.Part5.Transport.IntertwiningRecovery

/-!
# 構成14.10c　単元の逆元欄と比較不変性

## Implementation notes

定義8.5 の逆元は存在すれば一意だが、組立前は誤った値を記入できる。
構造比較そのものは allFunctor で全て移る。逆元欄も含む規則の表示には、
単元の式だけの成否と、全許容条件の成否とを各特殊化で別々に照合する。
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

/-- 逆元の欄の正しさ。Law や辺の残差が消えない場合も独立に判定する。 -/
def units (x : Raw D R) : Prop :=
  ∀ i, x.inverse i *
    MvPolynomial.aeval x.data.coordinates ((D.spec x.index).unitValue i) = 1

/-- 許容判定は全逆元欄の正しさを含む。 -/
theorem units_of_valid (h : valid D x) : units x := h.2.2.2.2.2.2.2

/-- 逆元の正しさを他の許容条件の失敗で隠さない比較。
単元の値自体は比較で変わり得るため、逆元の値の一致は課さない。 -/
def Corresponds (t : Terms D) (x y : Raw D R) (f : Label D R x.index y.index) : Prop :=
  Matches t x y f ∧ ∀ {A : Type u} [CommRing A] [Algebra k A] (ρ : R →ₐ[k] A),
    (units (rawMap D ρ x) ↔ units (rawMap D ρ y)) ∧
    (valid D (rawMap D ρ x) ↔ valid D (rawMap D ρ y))

/-- 定義8.1 の比較不変性を元の係数で読む。 -/
theorem invariant (h : Corresponds t x y f) : valid D x ↔ valid D y :=
  (h.2 (AlgHom.id k R)).2

/-- 逆元欄の正しさは他の許容条件を問わず比較不変。 -/
theorem units_iff (h : Corresponds t x y f) : units x ↔ units y :=
  (h.2 (AlgHom.id k R)).1

/-- 定義8.1 の比較不変性が逆元の正しい記録に指定されていれば、
各特殊化での逆元の対応だけを構造比較に加えればよい。 -/
theorem corresponds_of_invariant
    (hi : ∀ {A : Type u} [CommRing A] [Algebra k A] {a b : Raw D A}
      {l : Label D A a.index b.index}, Matches t a b l → units a → units b →
        (valid D a ↔ valid D b))
    (h : Matches t x y f)
    (u : ∀ {A : Type u} [CommRing A] [Algebra k A] (ρ : R →ₐ[k] A),
      units (rawMap D ρ x) ↔ units (rawMap D ρ y)) : Corresponds t x y f := by
  refine ⟨h,?_⟩
  intro A _ _ ρ
  have e := u ρ
  have a := hi (matches_map ρ h)
  exact ⟨e,fun p => (a (units_of_valid p) (e.mp (units_of_valid p))).mp p,
    fun q => (a (e.mpr (units_of_valid q)) (units_of_valid q)).mpr q⟩

/-- 許容された二対象の間では構造比較だけで十分である。 -/
theorem corresponds_iff (hx : valid D x) (hy : valid D y) :
    Corresponds t x y f ↔ Matches t x y f := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro A _ _ ρ
  have p := valid_map D ρ hx
  have q := valid_map D ρ hy
  exact ⟨⟨fun _ => units_of_valid q,fun _ => units_of_valid p⟩,fun _ => q,fun _ => p⟩

/-- 許容比較からの構成。 -/
theorem corresponds_normal (t : Terms D) {a b : Record D R} (l : a ⟶ b) :
    Corresponds t (underlying a) (underlying b) (normalLabel D l) :=
  (corresponds_iff ((normal D R).symm a).property ((normal D R).symm b).property).mpr
    (matches_normal t l)

/-- 全生記録の比較の恒等。 -/
theorem corresponds_id (c : Coherent t R) (x : Raw D R) :
    Corresponds t x x (Label.identity D R x.index) :=
  ⟨identity c x,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

/-- 全生記録の比較の合成。 -/
theorem corresponds_trans (c : Coherent t R) (a : Corresponds t x y f)
    (b : Corresponds t y z g) : Corresponds t x z (f.trans g) :=
  ⟨product c a.1 b.1,fun ρ =>
    ⟨(a.2 ρ).1.trans (b.2 ρ).1,(a.2 ρ).2.trans (b.2 ρ).2⟩⟩

/-- 全生記録の比較の逆。 -/
theorem corresponds_symm (a : Corresponds t x y f) : Corresponds t y x f.symm :=
  ⟨matches_symm a.1,fun ρ => ⟨(a.2 ρ).1.symm,(a.2 ρ).2.symm⟩⟩

/-- 構造の可換式を直接移し、独立な許容性の照合では係数写像を合成する。 -/
theorem corresponds_map (b : R →ₐ[k] S) (h : Corresponds t x y f) :
    Corresponds t (rawMap D b x) (rawMap D b y) (f.map b.toRingHom) :=
  ⟨matches_map b h.1,fun ρ => h.2 (ρ.comp b)⟩


end Intertwining
end SHIGURE.Transport.Constraint
