import Formal.SHIGURE.Part5.Geometry.IndicatorDimension

/-!
# 定理D.3　零・非零分割に沿う指示関数の複製

## Implementation notes

定理D.3 の有限列 `a` について、零になる添字の集合を `Finset` で表す。
各片の代表点を一律に要求すると空の片が扱えないため、点がある片だけで代表を選ぶ。
片ごとの定値性は代表によらず値が一致することの証明に使い、コピーの型には含めない。
全コピーを依存和で添字付けすると、補題D.2 の条件列を片ごとの長さで渡せる。
有限表示は原始式を構成する段階で使うので、ここでは可換環上で計算する。
-/

noncomputable section
open Classical
namespace SHIGURE.Diagnostic.Copies

variable {A : Type} [CommRing A] {n : ℕ} (a : Fin n → A) (β : PrimeSpectrum A → ℕ)

/-- 定理D.3 の点 `x` が属する片の添字。剰余体での零を素イデアルへの所属で表す。 -/
def zeroSet (x : PrimeSpectrum A) : Finset (Fin n) :=
  Finset.univ.filter fun i => a i ∈ x.asIdeal

/-- 定理D.3 の `zeroSet` に対する各座標の判定。 -/
theorem mem_zeroSet (x : PrimeSpectrum A) (i : Fin n) :
    i ∈ zeroSet a x ↔ a i ∈ x.asIdeal := by
  simp [zeroSet]

/-- 定理D.3 の片の値 β_Z。空の片にはコピーを置かない。 -/
def multiplicity (Z : Finset (Fin n)) : ℕ :=
  if p : ∃ x, zeroSet a x = Z then β p.choose else 0

/-- 定理D.3 の分割上の定値性 `hb` から、各点でコピー数が関数値に一致する。 -/
theorem multiplicity_zeroSet
    (hb : ∀ x y : PrimeSpectrum A, (∀ i, a i ∈ x.asIdeal ↔ a i ∈ y.asIdeal) → β x = β y)
    (x : PrimeSpectrum A) : multiplicity a β (zeroSet a x) = β x := by
  have p : ∃ y, zeroSet a y = zeroSet a x := ⟨x, rfl⟩
  rw [multiplicity, dif_pos p]
  apply hb
  intro i
  rw [← mem_zeroSet, ← mem_zeroSet, p.choose_spec]

/-- 定理D.3 の空の片の判定から得るコピー数。空スキームでも適用できる。 -/
theorem multiplicity_of_empty (Z : Finset (Fin n)) (p : ¬ ∃ x, zeroSet a x = Z) :
    multiplicity a β Z = 0 := by
  rw [multiplicity, dif_neg p]

/-- 定理D.3 の有限なコピー添字。第一成分が片、第二成分がその中での番号。 -/
abbrev Index := Σ Z : Finset (Fin n), Fin (multiplicity a β Z)

/-- 定理D.3 の零関数に用いる空の直和の添字。 -/
theorem isEmpty_index_zero : IsEmpty (Index a 0) := by
  constructor
  rintro ⟨Z, j⟩
  have h := j.isLt
  simp [multiplicity] at h

/-- 定理D.3 の各コピーで補題D.2 に渡す零条件の個数。 -/
def r (i : Index a β) : ℕ := i.1.card

/-- 定理D.3 の片の零条件を、元の添字の昇順に並べた補題D.2 の列。 -/
def g (i : Index a β) (j : Fin (r a β i)) : A :=
  a (i.1.orderIsoOfFin rfl j).val

/-- 定理D.3 の非零条件を補題D.2 の全支持の読み出し一つにまとめる。 -/
def h (i : Index a β) : A := ∏ j ∈ i.1ᶜ, a j

/-- 定理D.3 で全添字が零条件の片ならば、非零条件は空積である。 -/
theorem h_of_eq_univ (i : Index a β) (p : i.1 = Finset.univ) : h a β i = 1 := by
  simp [h, p]

/-- 定理D.3 の `g` の列の全消滅は、片の各零条件の成立と同値。 -/
theorem g_mem_iff (i : Index a β) (x : PrimeSpectrum A) :
    (∀ j, g a β i j ∈ x.asIdeal) ↔ ∀ j ∈ i.1, a j ∈ x.asIdeal := by
  constructor
  · intro hg j hj
    obtain ⟨k, hk⟩ := (i.1.orderIsoOfFin rfl).surjective ⟨j, hj⟩
    simpa only [g, hk] using hg k
  · exact fun hg j => hg _ (i.1.orderIsoOfFin rfl j).property

/-- 定理D.3 の片を補題D.2 の指示条件で判定する。積の非零性には点の素性を使う。 -/
theorem indicator_iff (i : Index a β) (x : PrimeSpectrum A) :
    ((∀ j, g a β i j ∈ x.asIdeal) ∧ h a β i ∉ x.asIdeal) ↔ i.1 = zeroSet a x := by
  rw [g_mem_iff, h, Ideal.IsPrime.prod_mem_iff]
  constructor
  · rintro ⟨hg, hh⟩
    ext j
    rw [mem_zeroSet]
    exact ⟨hg j, fun hj => byContradiction fun h' => hh ⟨j, Finset.mem_compl.mpr h', hj⟩⟩
  · intro p
    rw [p]
    exact ⟨fun j => (mem_zeroSet a x j).mp, fun ⟨j, hj, hj'⟩ =>
      Finset.mem_compl.mp hj ((mem_zeroSet a x j).mpr hj')⟩

/-- 定理D.3 の次元計算に用いる総和公式。本文の `hb` は零・非零分割上の定値性で、
各項は補題D.2 の `Indicator.finrank_fiber` の右辺に対応する。 -/
theorem sum_indicator
    (hb : ∀ x y : PrimeSpectrum A, (∀ i, a i ∈ x.asIdeal ↔ a i ∈ y.asIdeal) → β x = β y)
    (x : PrimeSpectrum A) :
    (∑ i : Index a β, if (∀ j, g a β i j ∈ x.asIdeal) ∧ h a β i ∉ x.asIdeal
      then 1 else 0) = β x := by
  simp_rw [indicator_iff]
  rw [Fintype.sum_sigma, Finset.sum_eq_single (zeroSet a x)]
  · simp [multiplicity_zeroSet a β hb]
  · intro Z _ hZ
    simp [hZ]
  · simp

end SHIGURE.Diagnostic.Copies
