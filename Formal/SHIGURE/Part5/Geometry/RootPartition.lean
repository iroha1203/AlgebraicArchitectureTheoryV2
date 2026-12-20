import Formal.SHIGURE.Part2.AffineFoundations
import Formal.SHIGURE.Part5.Geometry.RootEvaluation

/-!
# 補題D.1　有限根スキームの切断と値ごとの冪等元

## Implementation notes

切断が実際に取る値を添字にすれば、診断係数の集合が無限でも補題B.1を適用できる。
係数変更後に像を取り直すと、逆像が空になった値を比較できない。そこで元の添字を保ち、
根代数の写像で冪等元を移す。根の番号付けは必要なく、空の根スキームでは添字も空になる。
-/

open AlgebraicGeometry Polynomial TopologicalSpace

noncomputable section
namespace SHIGURE.FiniteRoot

variable {A Λ : Type*} [CommRing A] {P : A[X]}
  (s : LocallyConstant (PrimeSpectrum (AdjoinRoot P)) Λ)

/-- 補題D.1 の切断の値ごとの完全直交冪等元。アフィン性と局所定数性から
`range_finite` で添字の有限性を得て、補題B.1 を各値の逆像による分割に適用する。 -/
def sectionIdempotents :
    letI := s.range_finite.fintype
    {e : Set.range s → AdjoinRoot P // CompleteOrthogonalIdempotents e} := by
  letI := s.range_finite.fintype
  let U (i : Set.range s) : Clopens (Spec (.of (AdjoinRoot P))) :=
    ⟨{x | s x = i.val}, s.isLocallyConstant.isClopen_fiber i.val⟩
  refine clopenPartitionEquiv.symm ⟨U, ?_, fun x => ⟨⟨s x, x, rfl⟩, rfl⟩⟩
  intro i j hij
  apply Clopens.coe_disjoint.mp
  exact Set.disjoint_left.mpr fun _ hi hj => hij (Subtype.ext (hi.symm.trans hj))

/-- 補題D.1 の `sectionIdempotents` の計算式。補題B.1 の逆対応により、
`simp` は冪等元の基本開集合を切断の値の逆像に書き換える。 -/
@[simp]
theorem basicOpen_sectionIdempotents (i : Set.range s) :
    (PrimeSpectrum.basicOpen ((sectionIdempotents s).val i) : Set _) = s ⁻¹' {i.val} := by
  letI := s.range_finite.fintype
  rw [← coe_clopenPartitionEquiv (sectionIdempotents s) i]
  simp only [sectionIdempotents, Equiv.apply_symm_apply]
  rfl

/-- 補題D.1 の係数変更。補題B.1 の逆像公式により、任意の係数写像に対して
`simp` は移した冪等元の基本開集合を引き戻した切断の同じ値の逆像に書き換える。 -/
@[simp]
theorem basicOpen_map_sectionIdempotents {B : Type*} [CommRing B] (b : A →+* B)
    (i : Set.range s) :
    (PrimeSpectrum.basicOpen (AdjoinRoot.map b P (P.map b) dvd_rfl
      ((sectionIdempotents s).val i)) : Set _) =
      LocallyConstant.comap ⟨PrimeSpectrum.comap (AdjoinRoot.map b P (P.map b) dvd_rfl),
        PrimeSpectrum.continuous_comap _⟩ s ⁻¹' {i.val} := by
  letI := s.range_finite.fintype
  have h := congrFun (clopenPartitionEquiv_preimage
    (AdjoinRoot.map b P (P.map b) dvd_rfl) (sectionIdempotents s)) i
  simp only [coe_clopenPartitionEquiv, basicOpen_sectionIdempotents, Function.comp_apply] at h
  exact h.symm

/-- 補題D.1・D.6 の幾何ファイバー上で、値に対応する冪等元はその値を取る根で
ちょうど 1 になる。本文のモニック性と幾何点の代数閉性を `fiberSectionsEquiv` に使う。 -/
theorem lift_sectionIdempotents_eq_one_iff {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (h : P.Monic) (b : A →+* Ω) (a : values P b) (i : Set.range s) :
    AdjoinRoot.lift b a.val (value_eval₂_eq_zero a) ((sectionIdempotents s).val i) = 1 ↔
      fiberSectionsEquiv Λ h b (LocallyConstant.comap
        ⟨PrimeSpectrum.comap (AdjoinRoot.map b P (P.map b) dvd_rfl),
          PrimeSpectrum.continuous_comap _⟩ s) a = i.val := by
  letI := s.range_finite.fintype
  have he := IsIdempotentElem.iff_eq_zero_or_one.mp
    (((sectionIdempotents s).property.idem i).map (AdjoinRoot.lift b a.val (value_eval₂_eq_zero a)))
  rw [fiberSectionsEquiv_comap_map]
  have hx := Set.ext_iff.mp (basicOpen_sectionIdempotents s i)
    ⟨RingHom.ker (AdjoinRoot.lift b a.val (value_eval₂_eq_zero a)), RingHom.ker_isPrime _⟩
  exact ⟨fun h₁ => hx.mp (h₁.trans_ne one_ne_zero), fun hs => he.resolve_left (hx.mpr hs)⟩

end SHIGURE.FiniteRoot
