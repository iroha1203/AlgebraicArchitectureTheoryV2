import Formal.SHIGURE.Part5.Geometry.RootScheme
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# 定理16.9　読み出し値の同値分割を固定する局所閉部分スキーム

## Implementation notes

構成16.8 のアフィンチャート上で、読み出しごとに Source の分割を指定する。
幾何点の集合だけでは商環に残る冪零元を記述できないため、同じブロック内の差で
生成したイデアルで割り、異なるブロック間の差の積で局所化する。有限性により
開条件は一つの基本開集合で表せる。積の添字を順序対にすれば代表元の選択が不要になり、
異なるブロックがないときにも空積が 1 となる。
-/

open AlgebraicGeometry CategoryTheory CommRingCat

noncomputable section
namespace SHIGURE.Diagnostic.Scalar

universe u
variable {S L : Type*} {A : Type u} [CommRing A] (a : L → S → A) (r : L → Setoid S)

/-- 定理16.9 の同じブロック内の差が生成するイデアル。構成16.8 の正則読み出しを使う。 -/
def stratumIdeal : Ideal A :=
  Ideal.span {z | ∃ l x y, (r l).r x y ∧ a l x - a l y = z}

/-- 定理16.9 の閉条件。任意の可換環への写像について生成元で消滅を判定する。 -/
theorem stratumIdeal_le_ker_iff {B : Type*} [CommRing B] (b : A →+* B) :
    stratumIdeal a r ≤ RingHom.ker b ↔ ∀ l x y, (r l).r x y → b (a l x) = b (a l y) := by
  rw [stratumIdeal, Ideal.span_le]
  constructor
  · intro h l x y e
    have hz := h (show a l x - a l y ∈ {z | ∃ l x y, (r l).r x y ∧ a l x - a l y = z}
      from ⟨l, x, y, e, rfl⟩)
    rwa [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero] at hz
  · rintro h _ ⟨l, x, y, e, rfl⟩
    exact RingHom.mem_ker.mpr ((map_sub b _ _).trans (sub_eq_zero.mpr (h l x y e)))

variable [Finite S] [Finite L]

/-- 定理16.9 の開条件を与える差の積。構成16.8 の添字と Source の有限性を用いる。 -/
def stratumDenom : A ⧸ stratumIdeal a r := by
  letI := Fintype.ofFinite {p : L × S × S // ¬ (r p.1).r p.2.1 p.2.2}
  exact ∏ p : {p : L × S × S // ¬ (r p.1).r p.2.1 p.2.2},
    Ideal.Quotient.mk (stratumIdeal a r) (a p.val.1 p.val.2.1 - a p.val.1 p.val.2.2)

/-- 定理16.9 の開条件。任意の商環からの写像で、積の可逆性を各差の可逆性に帰着する。 -/
theorem isUnit_stratumDenom_iff {B : Type*} [CommRing B] (f : A ⧸ stratumIdeal a r →+* B) :
    IsUnit (f (stratumDenom a r)) ↔ ∀ l x y, ¬ (r l).r x y →
      IsUnit (f (Ideal.Quotient.mk (stratumIdeal a r) (a l x - a l y))) := by
  letI := Fintype.ofFinite {p : L × S × S // ¬ (r p.1).r p.2.1 p.2.2}
  rw [stratumDenom, map_prod, IsUnit.prod_univ_iff]
  exact ⟨fun h l x y e => h ⟨(l, x, y), e⟩, fun h p => h _ _ _ p.property⟩

/-- 定理16.9 の指定分割を表す座標環。構成16.8 の有限性の下で商環を差の積で局所化する。 -/
abbrev StratumRing := Localization.Away (stratumDenom a r)

/-- 定理16.9 の局所閉部分スキームの構造射に対応する環準同型。 -/
def stratumMap : A →+* StratumRing a r :=
  (algebraMap (A ⧸ stratumIdeal a r) (StratumRing a r)).comp (Ideal.Quotient.mk _)

/-- 定理16.9 の局所閉部分スキームの包含。構成16.8 のアフィンチャートを終域とする。 -/
def stratumInclusion : Spec (.of (StratumRing a r)) ⟶ Spec (.of A) :=
  Spec.map (ofHom (stratumMap a r))

/-- 定理16.9 の局所閉性。商写像の全射性と有限積による基本開集合から従う。 -/
theorem isImmersion_stratumInclusion : IsImmersion (stratumInclusion a r) := by
  haveI : IsClosedImmersion (Spec.map (ofHom (Ideal.Quotient.mk (stratumIdeal a r)))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  rw [stratumInclusion, stratumMap, ofHom_comp, Spec.map_comp]
  exact IsImmersion.comp _ _

/-- 定理16.9 の同じブロック内での等式。仮定は指定分割で二つの Source が同値という条件。 -/
theorem stratumMap_eq (l : L) (x y : S) (h : (r l).r x y) :
    stratumMap a r (a l x) = stratumMap a r (a l y) := by
  apply congrArg (algebraMap (A ⧸ stratumIdeal a r) (StratumRing a r))
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨l, x, y, h, rfl⟩)

/-- 定理16.9 の異なるブロック間での差の可逆性。指定分割の非同値性だけを使う。 -/
theorem isUnit_stratumMap_sub (l : L) (x y : S) (h : ¬ (r l).r x y) :
    IsUnit (stratumMap a r (a l x) - stratumMap a r (a l y)) := by
  rw [← map_sub]
  exact (isUnit_stratumDenom_iff a r (algebraMap _ (StratumRing a r))).mp
    (IsLocalization.Away.algebraMap_isUnit (stratumDenom a r)) l x y h

/-- 定理16.9 の商と局所化の普遍性。任意の可換環における等式と単元条件が持ち上げを与える。 -/
theorem exists_stratum_lift {B : Type*} [CommRing B] (b : A →+* B)
    (he : ∀ l x y, (r l).r x y → b (a l x) = b (a l y))
    (hu : ∀ l x y, ¬ (r l).r x y → IsUnit (b (a l x) - b (a l y))) :
    ∃ p : StratumRing a r →+* B, p.comp (stratumMap a r) = b := by
  let f := Ideal.Quotient.lift (stratumIdeal a r) b
    (fun _ hz => RingHom.mem_ker.mp ((stratumIdeal_le_ker_iff a r b).mpr he hz))
  have hf : IsUnit (f (stratumDenom a r)) := by
    apply (isUnit_stratumDenom_iff a r f).mpr
    intro l x y h
    change IsUnit (b (a l x - a l y))
    rw [map_sub]
    exact hu l x y h
  refine ⟨IsLocalization.Away.lift (stratumDenom a r) hf, ?_⟩
  ext x
  exact IsLocalization.Away.lift_eq (stratumDenom a r) hf (Ideal.Quotient.mk _ x)

variable {Ω : Type*} [Field Ω]

/-- 定理16.9 の幾何点での分割の判定。体では単元は零にならず、代数閉性は不要。 -/
theorem stratum_eq_iff (p : StratumRing a r →+* Ω) (l : L) (x y : S) :
    p (stratumMap a r (a l x)) = p (stratumMap a r (a l y)) ↔ (r l).r x y := by
  refine ⟨fun e => ?_, fun h => congrArg p (stratumMap_eq a r l x y h)⟩
  by_contra h
  exact ((isUnit_stratumMap_sub a r l x y h).map p).ne_zero
    ((map_sub p _ _).trans (sub_eq_zero.mpr e))

/-- 定理16.9 の幾何点の経由条件。任意の体で、指定した等号関係が必要十分となる。 -/
theorem exists_stratum_lift_iff (b : A →+* Ω) :
    (∃ p : StratumRing a r →+* Ω, p.comp (stratumMap a r) = b) ↔
      ∀ l x y, b (a l x) = b (a l y) ↔ (r l).r x y := by
  constructor
  · rintro ⟨p, rfl⟩
    exact stratum_eq_iff a r p
  · intro h
    exact exists_stratum_lift a r b (fun l x y => (h l x y).mpr)
      (fun l x y e => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (mt (h l x y).mp e)))

/-- 定理16.9 の局所閉部分スキームを経由する幾何点。指定分割を実現する体値点は
包含がモノ射なのでスキーム射として一意に持ち上がる。 -/
theorem existsUnique_stratumInclusion_iff {K : Type u} [Field K]
    (b : Spec (.of K) ⟶ Spec (.of A)) :
    (∃! p : Spec (.of K) ⟶ Spec (.of (StratumRing a r)), p ≫ stratumInclusion a r = b) ↔
      ∀ l x y, (Spec.preimage b).hom (a l x) = (Spec.preimage b).hom (a l y) ↔ (r l).r x y := by
  rw [← exists_stratum_lift_iff a r (Spec.preimage b).hom]
  constructor
  · rintro ⟨p, rfl, _⟩
    refine ⟨(Spec.preimage p).hom, ?_⟩
    rw [Spec.preimage_comp, stratumInclusion, Spec.preimage_map]
    rfl
  · rintro ⟨p, hp⟩
    haveI := isImmersion_stratumInclusion a r
    have h : Spec.map (ofHom p) ≫ stratumInclusion a r = b := by
      rw [stratumInclusion, ← Spec.map_comp, ← ofHom_comp, hp, ofHom_hom, Spec.map_preimage]
    exact ⟨_, h, fun q hq => (cancel_mono (stratumInclusion a r)).mp (hq.trans h.symm)⟩

end SHIGURE.Diagnostic.Scalar
