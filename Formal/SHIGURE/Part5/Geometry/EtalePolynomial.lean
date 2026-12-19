import Formal.SHIGURE.Part5.Geometry.EtaleEvaluate
import Formal.SHIGURE.Part5.Geometry.EtaleLocal
import Mathlib.Algebra.Polynomial.Lifts

/-!
# 補題D.1　モニック多項式の étale 近傍への降下

## Implementation notes

各係数の代表を選んだ後、持ち上げを指定した近傍の圏で有限離散図式の錐を取る。
共通の近傍の関数環から厳密局所環への射は単射とは限らないため、最高次係数の
任意の代表を使うとモニック性を失い得る。そこで mathlib の多項式の持ち上げを使い、
最高次係数を 1 に指定する。
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.SmallEtale

variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B) [IsSepClosed Ω]

/-- 補題D.1 の有限個の芽を同じ近傍に降ろす。各代表は `exists_section`、
共通細分は `cofiltered` から得る。添字が空の場合も含む。 -/
theorem exists_sections {ι : Type*} [Finite ι] (a : ι → strictRing x) :
    ∃ (U : B.Etale) (y : (lifts x).obj U) (s : ι → functions U),
      ∀ i, sectionGerm x y (s i) = a i := by
  letI := Fintype.ofFinite ι
  haveI := cofiltered x
  choose U y s hs using fun i => exists_section x (a i)
  let F := Discrete.functor (fun i => (lifts x).elementsMk (U i) (y i))
  let c := IsCofiltered.cone F
  let f (i : ι) : c.pt.1 ⟶ U i := (c.π.app ⟨i⟩).val
  have hf (i : ι) : (lifts x).map (f i) c.pt.2 = y i := (c.π.app ⟨i⟩).property
  refine ⟨c.pt.1, c.pt.2, fun i => res (f i) (s i), fun i => ?_⟩
  rw [sectionGerm_res, hf, hs]

/-- 補題D.1 の有限分離拡大に使うモニック多項式を一つの近傍へ降ろす。
台が有限であることから全係数が同時に持ち上がる。 -/
theorem exists_monic (P : Polynomial (strictRing x)) (hP : P.Monic) :
    ∃ (U : B.Etale) (y : (lifts x).obj U) (p : Polynomial (functions U)),
      p.Monic ∧ p.map (sectionGerm x y) = P := by
  obtain ⟨U, y, s, hs⟩ := exists_sections x (fun i : P.support => P.coeff i)
  have hl : P ∈ Polynomial.lifts (sectionGerm x y) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    by_cases hi : i ∈ P.support
    · exact ⟨s ⟨i, hi⟩, hs ⟨i, hi⟩⟩
    · exact ⟨0, (map_zero _).trans (Polynomial.notMem_support_iff.mp hi).symm⟩
  obtain ⟨p, hp, _, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hP
  exact ⟨U, y, p, hm, hp⟩

/-- 補題D.1 の剰余体のモニック多項式を近傍に組み込むための係数の持ち上げ。
局所性は `local_strictRing`、剰余写像の全射性は商環の構成から得る。 -/
theorem exists_monic_residue (P : Polynomial (IsLocalRing.ResidueField (strictRing x)))
    (hP : P.Monic) :
    ∃ (U : B.Etale) (y : (lifts x).obj U) (p : Polynomial (functions U)),
      p.Monic ∧ p.map ((IsLocalRing.residue (strictRing x)).comp (sectionGerm x y)) = P := by
  have hl : P ∈ Polynomial.lifts (IsLocalRing.residue (strictRing x)) :=
    (Polynomial.lifts_iff_coeff_lifts P).mpr fun i => IsLocalRing.residue_surjective (P.coeff i)
  obtain ⟨q, hq, _, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hP
  obtain ⟨U, y, p, hp, he⟩ := exists_monic x q hm
  exact ⟨U, y, p, hp, by rw [← Polynomial.map_map, he, hq]⟩

end SHIGURE.SmallEtale
