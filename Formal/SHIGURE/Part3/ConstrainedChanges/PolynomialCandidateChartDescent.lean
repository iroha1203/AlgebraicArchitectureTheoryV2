import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialEvaluationChartExamples
import Formal.SHIGURE.Part2.Schemes.FppfBaseMaps
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-! # Descent of the original equation-and-unit candidate charts

The inverse coordinate is generated from the original unit condition. Its
transport is forced by the unit equation, rather than supplied as a new
cocycle certificate. The same chart is tested on the actual D(2), D(3)
cover, retaining its independent equation and unit counterexamples.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialEvaluationChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial

variable {k : Type u} [CommRing k] (P : PolynomialEvaluationChart k)
  {R : Type u} [CommRing R] [Algebra k R]

/-- The inverse generated from an independent point satisfies the original unit equation. -/
theorem extendedPoint_inverse_mul (x : P.Point (R := R)) (j : Fin P.unitCount) :
    P.extendedPoint x (.inr j) * aeval x.val (P.unitValue j) = 1 :=
  (x.property.2 j).val_inv_mul

/-- Every algebra map carries the generated inverse to the generated inverse of the transported unit. -/
theorem extendedPoint_map_inverse {S : Type u} [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (x : P.Point (R := R)) (j : Fin P.unitCount) :
    f (P.extendedPoint x (.inr j)) = P.extendedPoint (P.mapPoint f x) (.inr j) := by
  have mapped (l : Fin P.unitCount) :
      f (P.extendedPoint x (.inr l)) * aeval (P.mapPoint f x).val (P.unitValue l) = 1 := by
    change f (P.extendedPoint x (.inr l)) *
      aeval (fun i => f (x.val i)) (P.unitValue l) = 1
    rw [← MvPolynomial.comp_aeval_apply, ← map_mul, P.extendedPoint_inverse_mul, map_one]
  exact congrFun (P.inverse_variables_unique (P.mapPoint f x).val
    (fun l => f (P.extendedPoint x (.inr l)))
    (fun l => P.extendedPoint (P.mapPoint f x) (.inr l)) mapped
    (fun l => P.extendedPoint_inverse_mul (P.mapPoint f x) l)) j

/-- The original coordinate tuple, including its generated inverses, is natural on all base-scheme tests. -/
theorem schemePointEquiv_precomp
    {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T)
    (g : T ⟶ SHIGURE.specOver P.CoordinateRing) :
    letI := SHIGURE.globalSectionsAlgebra T
    letI := SHIGURE.globalSectionsAlgebra T'
    P.schemePointEquiv T' (f ≫ g) =
      P.mapPoint (SHIGURE.globalSectionsMap f) (P.schemePointEquiv T g) := by
  letI := SHIGURE.globalSectionsAlgebra T
  letI := SHIGURE.globalSectionsAlgebra T'
  change P.pointEquiv (SHIGURE.specOverPointEquiv T' P.CoordinateRing (f ≫ g)) = _
  rw [SHIGURE.specOverPointEquiv_precomp, P.pointEquiv_natural]
  rfl

/-- Over the same fixed chart, two inverse families satisfying the original equations coincide on every overlap. -/
theorem inverse_overlap_unique (x : P.Point (R := R))
    (t : Fin P.unitCount → R)
    (equations : ∀ j, t j * aeval x.val (P.unitValue j) = 1) :
    t = fun j => P.extendedPoint x (.inr j) :=
  P.inverse_variables_unique x.val t (fun j => P.extendedPoint x (.inr j))
    equations (fun j => P.extendedPoint_inverse_mul x j)

/-- Independent equation-and-unit tuples over the global section algebra of an original test scheme. -/
abbrev TestPoint (T : Over (Spec (CommRingCat.of k))) : Type u :=
  letI := SHIGURE.globalSectionsAlgebra T
  P.Point (R := Γ(T.left, ⊤))

/-- Restrict the original tuple to a test scheme, generating its inverse entries from the transported unit condition. -/
def restrictTestPoint {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T)
    (x : P.TestPoint T) : P.TestPoint T' := by
  letI := SHIGURE.globalSectionsAlgebra T
  letI := SHIGURE.globalSectionsAlgebra T'
  exact P.mapPoint (SHIGURE.globalSectionsMap f) x

/-- The test over the original base ring on a member of the actual cover. -/
def coverTest (T : Over (Spec (CommRingCat.of k))) (cover : SHIGURE.SchemeDescent.FppfCover.{u,v} T.left)
    (i : cover.I₀) : Over (Spec (CommRingCat.of k)) :=
  Over.mk (cover.f i ≫ T.hom)

/-- The original covering arrow retains its original triangle over Spec k. -/
def coverTestMap (T : Over (Spec (CommRingCat.of k))) (cover : SHIGURE.SchemeDescent.FppfCover.{u,v} T.left)
    (i : cover.I₀) : coverTest T cover i ⟶ T :=
  Over.homMk (cover.f i) rfl

/-- Compatible original local tuples yield exactly one independent global tuple, retaining every original local value. -/
theorem existsUnique_testPoint_of_fppf
    (T : Over (Spec (CommRingCat.of k))) (cover : SHIGURE.SchemeDescent.FppfCover.{u,v} T.left)
    (L : ∀ i, P.TestPoint (coverTest T cover i))
    (compatible : Presieve.Arrows.Compatible
      (yoneda.obj (SHIGURE.specOver P.CoordinateRing).left) cover.f
      (fun i => ((P.schemePointEquiv (coverTest T cover i)).symm (L i)).left)) :
    ∃! x : P.TestPoint T, ∀ i, P.restrictTestPoint (coverTestMap T cover i) x = L i := by
  letI := SHIGURE.globalSectionsAlgebra T
  let maps (i : cover.I₀) := (P.schemePointEquiv (coverTest T cover i)).symm (L i)
  letI : IsAffine (@SHIGURE.specOver k _ P.CoordinateRing _ _).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of P.CoordinateRing)))
  obtain ⟨g, hg, unique⟩ := SchemeDescent.fppfAffineTargetMaps_existUnique_onAnyBase
    cover (fun i => (maps i).left) compatible
  have over : g ≫ (SHIGURE.specOver P.CoordinateRing).hom = T.hom := by
    apply SchemeDescent.fppfCover_hom_ext cover
    intro i
    rw [← Category.assoc, hg i]
    exact Over.w (maps i)
  let G : T ⟶ SHIGURE.specOver P.CoordinateRing := Over.homMk g over
  have maps_eq (i : cover.I₀) : coverTestMap T cover i ≫ G = maps i := by
    apply Over.OverMorphism.ext
    exact hg i
  let x : P.TestPoint T := P.schemePointEquiv T G
  have recovery (i : cover.I₀) : P.restrictTestPoint (coverTestMap T cover i) x = L i := by
    letI := SHIGURE.globalSectionsAlgebra (coverTest T cover i)
    change P.mapPoint (SHIGURE.globalSectionsMap (coverTestMap T cover i))
      (P.schemePointEquiv T G) = L i
    rw [← P.schemePointEquiv_precomp, maps_eq]
    exact (P.schemePointEquiv (coverTest T cover i)).apply_symm_apply (L i)
  refine ⟨x, recovery, ?_⟩
  intro y hy
  apply (P.schemePointEquiv T).symm.injective
  change (P.schemePointEquiv T).symm y =
    (P.schemePointEquiv T).symm (P.schemePointEquiv T G)
  rw [Equiv.symm_apply_apply]
  apply Over.OverMorphism.ext
  apply unique
  intro i
  letI := SHIGURE.globalSectionsAlgebra (coverTest T cover i)
  have localEq : P.schemePointEquiv (coverTest T cover i)
      (coverTestMap T cover i ≫ (P.schemePointEquiv T).symm y) = L i := by
    rw [P.schemePointEquiv_precomp, Equiv.apply_symm_apply]
    exact hy i
  have whole : coverTestMap T cover i ≫ (P.schemePointEquiv T).symm y = maps i :=
    (P.schemePointEquiv (coverTest T cover i)).injective
      (localEq.trans ((P.schemePointEquiv (coverTest T cover i)).apply_symm_apply (L i)).symm)
  exact congrArg (fun m => m.left) whole

/-- The original tuple-to-Spec map commutes with restricting a test, retaining the entire original scheme morphism. -/
theorem schemePointEquiv_symm_restrict
    {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T) (x : P.TestPoint T) :
    (P.schemePointEquiv T').symm (P.restrictTestPoint f x) =
      f ≫ (P.schemePointEquiv T).symm x := by
  letI := SHIGURE.globalSectionsAlgebra T
  letI := SHIGURE.globalSectionsAlgebra T'
  apply (P.schemePointEquiv T').injective
  rw [Equiv.apply_symm_apply, P.schemePointEquiv_precomp, Equiv.apply_symm_apply]
  rfl

/-- Restricting one independent original point gives actual compatible local chart maps on every fppf cover. -/
theorem restrictTestPoint_compatible
    (T : Over (Spec (CommRingCat.of k))) (cover : SHIGURE.SchemeDescent.FppfCover.{u,v} T.left) (x : P.TestPoint T) :
    Presieve.Arrows.Compatible (yoneda.obj (SHIGURE.specOver P.CoordinateRing).left) cover.f
      (fun i => ((P.schemePointEquiv (coverTest T cover i)).symm
        (P.restrictTestPoint (coverTestMap T cover i) x)).left) := by
  intro i j Y p q w
  change p ≫ ((P.schemePointEquiv (coverTest T cover i)).symm
      (P.restrictTestPoint (coverTestMap T cover i) x)).left =
    q ≫ ((P.schemePointEquiv (coverTest T cover j)).symm
      (P.restrictTestPoint (coverTestMap T cover j) x)).left
  rw [P.schemePointEquiv_symm_restrict, P.schemePointEquiv_symm_restrict]
  change p ≫ cover.f i ≫ ((P.schemePointEquiv T).symm x).left =
    q ≫ cover.f j ≫ ((P.schemePointEquiv T).symm x).left
  rw [← Category.assoc, ← Category.assoc, w]

/-- Whole recovery of a local independent tuple also recovers its originally generated inverse, without extra witness data. -/
theorem testPoint_inverse_local_recovery
    (T : Over (Spec (CommRingCat.of k))) (cover : SHIGURE.SchemeDescent.FppfCover.{u,v} T.left)
    (L : ∀ i, P.TestPoint (coverTest T cover i)) (x : P.TestPoint T)
    (recovery : ∀ i, P.restrictTestPoint (coverTestMap T cover i) x = L i)
    (i : cover.I₀) (j : Fin P.unitCount) :
    letI := SHIGURE.globalSectionsAlgebra T
    letI := SHIGURE.globalSectionsAlgebra (coverTest T cover i)
    SHIGURE.globalSectionsMap (coverTestMap T cover i) (P.extendedPoint x (.inr j)) =
      P.extendedPoint (L i) (.inr j) := by
  letI := SHIGURE.globalSectionsAlgebra T
  letI := SHIGURE.globalSectionsAlgebra (coverTest T cover i)
  rw [P.extendedPoint_map_inverse]
  exact congrArg (fun z => P.extendedPoint z (.inr j)) (recovery i)

/-- Identity coefficient transport retains the originally generated inverse. -/
theorem extendedPoint_inverse_identity (x : P.Point (R := R)) (j : Fin P.unitCount) :
    P.extendedPoint (P.mapPoint (AlgHom.id k R) x) (.inr j) = P.extendedPoint x (.inr j) :=
  (P.extendedPoint_map_inverse (AlgHom.id k R) x j).symm

/-- Two coefficient changes give the same inverse as their composite, with the intermediate original point retained. -/
theorem extendedPoint_inverse_two_step {S T : Type u}
    [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (f : R →ₐ[k] S) (g : S →ₐ[k] T) (x : P.Point (R := R)) (j : Fin P.unitCount) :
    g (P.extendedPoint (P.mapPoint f x) (.inr j)) =
      P.extendedPoint (P.mapPoint (g.comp f) x) (.inr j) := by
  rw [← P.extendedPoint_map_inverse f x j]
  exact P.extendedPoint_map_inverse (g.comp f) x j

/-- Three coefficient changes satisfy the original triple-overlap inverse cocycle by uniqueness. -/
theorem extendedPoint_inverse_three_step {S T U : Type u}
    [CommRing S] [Algebra k S] [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (g : S →ₐ[k] T) (h : T →ₐ[k] U)
    (x : P.Point (R := R)) (j : Fin P.unitCount) :
    h (g (P.extendedPoint (P.mapPoint f x) (.inr j))) =
      P.extendedPoint (P.mapPoint (h.comp (g.comp f)) x) (.inr j) := by
  rw [← P.extendedPoint_map_inverse f x j]
  exact P.extendedPoint_map_inverse (h.comp (g.comp f)) x j

/-- If a legal change rescales the original unit value, its inverse transforms contragrediently rather than staying fixed. -/
theorem extendedPoint_inverse_rescale (x y : P.Point (R := R)) (u : Fin P.unitCount → Rˣ)
    (values : ∀ j, aeval y.val (P.unitValue j) = (u j : R) * aeval x.val (P.unitValue j)) :
    (fun j => P.extendedPoint y (.inr j)) =
      (fun j => (↑((u j)⁻¹) : R) * P.extendedPoint x (.inr j)) := by
  apply P.inverse_variables_unique y.val
  · intro j
    exact P.extendedPoint_inverse_mul y j
  · intro j
    rw [values j, mul_mul_mul_comm, Units.inv_mul, P.extendedPoint_inverse_mul, one_mul]

namespace CandidateChartDescentExamples

open SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-- The original independent nonlinear point satisfies both the equation and the unit condition. -/
def originalPoint : Examples.nonlinearPullbackChart.Point (R := ℤ) :=
  ⟨![0, 1], Examples.nonlinear_point_condition_positive⟩

/-- The original scalar unit polynomial is exactly one on the independent point. -/
theorem original_unit_value :
    aeval originalPoint.val (Examples.nonlinearPullbackChart.unitValue (0 : Fin 1)) = 1 := by
  change aeval (![0, 1] : Fin 2 → ℤ)
    (aeval (![MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2),
      MvPolynomial.X (1 : Fin 2)] : Fin 2 → MvPolynomial (Fin 2) ℤ)
      (MvPolynomial.X (1 : Fin 2))) = 1
  rw [MvPolynomial.aeval_X]
  change aeval (![0, 1] : Fin 2 → ℤ) (MvPolynomial.X (1 : Fin 2)) = 1
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Read the same legal nonlinear candidate on each member of the actual D(2), D(3) fppf family. -/
def localPoint (i : localCover.I₀) :
    Examples.nonlinearPullbackChart.Point (R := Γ(localCover.X i, ⊤)) :=
  Examples.nonlinearPullbackChart.mapPoint (Algebra.ofId ℤ Γ(localCover.X i, ⊤)) originalPoint

/-- The same independent local tuple has the original zero and unit coordinates on each actual cover member. -/
theorem localPoint_values (i : localCover.I₀) :
    (localPoint i).val (0 : Fin 2) = 0 ∧ (localPoint i).val (1 : Fin 2) = 1 := by
  constructor
  · change (Algebra.ofId ℤ Γ(localCover.X i, ⊤)) (0 : ℤ) = 0
    exact map_zero _
  · change (Algebra.ofId ℤ Γ(localCover.X i, ⊤)) (1 : ℤ) = 1
    exact map_one _

/-- Its original local inverse equation is generated without any added inverse-cocycle input. -/
theorem localPoint_inverse_equation (i : localCover.I₀) :
    Examples.nonlinearPullbackChart.extendedPoint (localPoint i) (.inr (0 : Fin 1)) *
      aeval (localPoint i).val (Examples.nonlinearPullbackChart.unitValue (0 : Fin 1)) = 1 :=
  Examples.nonlinearPullbackChart.extendedPoint_inverse_mul (localPoint i) (0 : Fin 1)

/-- The original equation-negative point is still rejected by the very same chart. -/
theorem original_equation_negative :
    ¬ Examples.nonlinearPullbackChart.PointCondition (![1, 1] : Fin 2 → ℤ) :=
  Examples.nonlinear_point_condition_equation_negative

/-- The original unit-negative point is rejected independently of its valid equation. -/
theorem original_unit_negative :
    ¬ Examples.nonlinearPullbackChart.PointCondition (![0, 0] : Fin 2 → ℤ) :=
  Examples.nonlinear_point_condition_unit_negative

/-- A wrong inverse is rejected at the same legal original point, rather than becoming a second witness. -/
theorem original_wrong_inverse :
    ¬ (2 : ℤ) * aeval originalPoint.val
      (Examples.nonlinearPullbackChart.unitValue (0 : Fin 1)) = 1 := by
  rw [original_unit_value, mul_one]
  exact (by decide : (2 : ℤ) ≠ 1)

/-- The original integral affine test retains its original structural map to Spec ℤ. -/
def originalTest : Over (Spec (CommRingCat.of ℤ)) := Over.mk (𝟙 _)

/-- The same independent legal nonlinear tuple is read in the actual global-section algebra of Spec ℤ. -/
def originalTestPoint : Examples.nonlinearPullbackChart.TestPoint originalTest := by
  letI := SHIGURE.globalSectionsAlgebra originalTest
  exact Examples.nonlinearPullbackChart.mapPoint (Algebra.ofId ℤ Γ(originalTest.left, ⊤)) originalPoint

/-- The actual D(2), D(3) charts carry the original tuple restricted along their original structural triangles. -/
def actualLocalPoint (i : localCover.I₀) :
    Examples.nonlinearPullbackChart.TestPoint (coverTest originalTest localCover i) :=
  Examples.nonlinearPullbackChart.restrictTestPoint (coverTestMap originalTest localCover i) originalTestPoint

/-- The two actual nonlinear local candidates glue to exactly one independent global point, with every original component recovered. -/
theorem actual_two_three_point_descent :
    ∃! x : Examples.nonlinearPullbackChart.TestPoint originalTest,
      ∀ i, Examples.nonlinearPullbackChart.restrictTestPoint (coverTestMap originalTest localCover i) x =
        actualLocalPoint i :=
  Examples.nonlinearPullbackChart.existsUnique_testPoint_of_fppf originalTest localCover actualLocalPoint
    (Examples.nonlinearPullbackChart.restrictTestPoint_compatible originalTest localCover originalTestPoint)

/-- Recovering the original two nonlinear chart points restores the whole independent global tuple, not merely its support. -/
theorem actual_two_three_point_whole_recovery
    (x : Examples.nonlinearPullbackChart.TestPoint originalTest)
    (recovers : ∀ i, Examples.nonlinearPullbackChart.restrictTestPoint
      (coverTestMap originalTest localCover i) x = actualLocalPoint i) : x = originalTestPoint := by
  obtain ⟨y, _hy, unique⟩ := actual_two_three_point_descent
  exact (unique x recovers).trans (unique originalTestPoint (fun _ => rfl)).symm

end CandidateChartDescentExamples
end SHIGURE.ConstrainedChanges.PolynomialEvaluationChart
