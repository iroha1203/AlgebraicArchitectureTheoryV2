import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Forest
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Full
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Small

/-!
# 定理20.14　任意の有限幅に対する分離

## Implementation notes

矢圏の各成分で零空間の同型を作る。支持包含との可換性はそれぞれの終域が
零であることから従う。実際に指定された Law 族の場合には定義16.1 の
一次コホモロジーへの同値を使って、診断全体の矢圏で同型を作る。
-/

namespace SHIGURE.LawSupport.Cycle

open CategoryTheory Diagnostic HomologicalComplex
universe r t j i u
noncomputable section

variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 幅 k の全範囲で両方の細い側の H¹ は零。 -/
theorem small_zero (closed : Bool) (A : Bounded (C k) k) :
    Subsingleton (((fine closed A.val).cochains Λ).homology 1) := by
  obtain ⟨i, hi⟩ := missing ((bounded_iff_ncard _ _).mp A.property)
  exact proper_zero Λ closed (fun h => hi (h.symm ▸ Set.mem_univ i))

/-- 定理20.14 の幅 k の観測族の自然同型。左右両端の全包含制限とも可換。 -/
def observationIso : (system k false).small Λ k ≅ (system k true).small Λ k :=
  NatIso.ofComponents (fun A =>
    zeroArrowIso (coarse_zero A.unop.val Λ) (small_zero k Λ false A.unop)
      (coarse_zero A.unop.val Λ) (small_zero k Λ true A.unop)) (by
      intro A B f
      apply Arrow.hom_ext
      · exact ModuleCat.hom_ext (LinearMap.ext fun _ => (coarse_zero B.unop.val Λ).elim _ _)
      · exact ModuleCat.hom_ext (LinearMap.ext fun _ => (small_zero k Λ true B.unop).elim _ _))

/-- 定理20.14 の観測値を制限込みの自然同型類としたときの等式。 -/
theorem observation_eq :
    (system k false).observation Λ k = (system k true).observation Λ k :=
  ((system k false).observation_eq_iff Λ k _).mpr ⟨observationIso k Λ⟩

/-- 定理20.14。各幅 k に対して原始入力から生成した二比較は観測が一致し安全性が異なる。 -/
theorem separates :
    (system k false).observation Λ k = (system k true).observation Λ k ∧
      (system k false).Safe Λ ∧ ¬ (system k true).Safe Λ :=
  ⟨observation_eq k Λ, path_safe Λ k, cycle_unsafe k Λ⟩

/-- 定理20.14 の帰結。全支持の安全性は定理20.4 のファイバー恒常性を満たさない。 -/
theorem insufficient :
    ¬ Query.Sufficient (fun closed => (system k closed).observation Λ k)
      (fun closed => (system k closed).Safe Λ) :=
  fun h => cycle_unsafe k Λ ((h (observation_eq k Λ)).mp (path_safe Λ k))

/-- 定理20.14 の各成分で一次コホモロジーが零なら族の一次コホモロジーも零。 -/
theorem family_zero {I : Type i} (K : I → Cells.{u})
    (h : ∀ i, Subsingleton (((K i).cochains Λ).homology 1)) :
    Subsingleton ((Family.complex K Λ).homology 1) :=
  ⟨fun _ _ => (h1Equiv K Λ).injective (funext fun i => (h i).elim _ _)⟩

variable {k} {L : Type} [Finite L] {W : L → Type t}
  (D : ReadingData.{0,t,j} (Source k) L W) (h : Sufficient D.value (read k))

/-- 定理20.14 の粗い側では任意の十分 Law 族の一次診断が零。 -/
theorem coarse_law_zero (closed : Bool) :
    Subsingleton (((system k closed).coarseInput D h).H Λ 1) :=
  family_zero Λ _ (fun a => coarse_zero ((system k closed).region D a) Λ)

/-- 定理20.14 の各幅 k 以下の十分な Law 族の細い側の一次診断は零。 -/
theorem fine_law_zero (closed : Bool) (hw : Width (read k) (read_surj k) D k) :
    Subsingleton (((system k closed).fineInput D h).H Λ 1) := by
  apply family_zero Λ ((system k closed).fineInput D h).visible
  intro a
  rw [(system k closed).fine_visible]
  exact small_zero k Λ closed ⟨_, hw a⟩

/-- 定理20.14 の任意の幅 k 以下の十分 Law 族で、診断比較も両端を含めて一致する。 -/
def lawIso (hw : Width (read k) (read_surj k) D k) :
    Arrow.mk (homologyMap ((system k false).lawMap Λ D h) 1) ≅
      Arrow.mk (homologyMap ((system k true).lawMap Λ D h) 1) :=
  zeroArrowIso (coarse_law_zero Λ D h false) (fine_law_zero Λ D h false hw)
    (coarse_law_zero Λ D h true) (fine_law_zero Λ D h true hw)

end
end SHIGURE.LawSupport.Cycle
