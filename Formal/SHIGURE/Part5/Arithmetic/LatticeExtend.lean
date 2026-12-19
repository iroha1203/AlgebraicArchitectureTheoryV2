import Formal.SHIGURE.Part5.Arithmetic.LatticeSaturated
import Mathlib.Algebra.Exact
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# 補題C.6　飽和部分格子の整数基底の延長

## Implementation notes

本文の整数対角化で使う商の無ねじれ性を `saturated_iff` で取り出し、PID 上の
有限生成無ねじれ加群の自由性を使って商写像を分裂させる。対角化で部分格子の
基底を選び直さず、指定された基底を直積基底の左側に保つ。右側の添字は商の
階数で定め、補題C.6 の直交射影後も同じ添字で基底を扱えるようにする。
-/

open Module Submodule
namespace SHIGURE.IntegerRegulator.Lattice

/-- 補題C.6 の整数基底延長。付録 C.6 冒頭の有限生成可換群と飽和部分群を取り、
補題の証明で選んだ部分群の任意の整数基底を延長する。商の自由性は飽和性から
従い、全体の自由性を別に仮定する必要はない。 -/
theorem exists_basis_extension_of_saturated {M I : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    (N : Submodule ℤ M) (h : Saturated N) (b : Basis I ℤ N) :
    ∃ c : Basis (I ⊕ Fin (finrank ℤ (M ⧸ N))) ℤ M, ∀ i, c (.inl i) = b i := by
  haveI : Module.IsTorsionFree ℤ (M ⧸ N) := (saturated_iff N).mp h
  haveI : Module.Free ℤ (M ⧸ N) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := N.mkQ.exists_rightInverse_of_surjective N.range_mkQ
  obtain ⟨e, he, _⟩ :=
    (LinearMap.exact_subtype_mkQ N).splitSurjectiveEquiv N.injective_subtype ⟨s, hs⟩
  refine ⟨(b.prod (finBasis ℤ (M ⧸ N))).map e.symm, fun i => ?_⟩
  rw [Basis.map_apply, Basis.prod_apply, Sum.elim_inl]
  exact (LinearMap.congr_fun he (b i)).symm

end SHIGURE.IntegerRegulator.Lattice
