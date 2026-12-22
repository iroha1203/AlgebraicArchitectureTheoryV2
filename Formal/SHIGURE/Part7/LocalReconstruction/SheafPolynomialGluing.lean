import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialBounds
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialPullbacks
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialHomDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialEffectiveDescent

/-! # Gluing whole polynomial tables and arbitrary comparisons

## Implementation notes

Theorem 22.2a(3) asks for recovery of every comparison, including maps of
different ranks. We first read the heterogeneous Part 3 Hom and transfer
its actual overlap and gluing conditions. Preservation of the primitive
equations is recovered from their validity on the local tables. In fixed
rank and degree, the effective descent theorem for equational models
recovers whole table objects with the given transitions as well.
-/

universe u v

namespace SHIGURE.Reconstruction.SheafPolynomial.ModelTable

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations SchemeDescent
  RealizationFamilies

noncomputable section

variable {X Y : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m n : T.signature.SortType → ℕ} {d e : SheafPolynomialDegreeBounds T.signature}

/-- The full set of graph arrows between actual bounded models of possibly different ranks. -/
abbrev ComparisonTables (A : SheafPolynomialModel X T m d) (B : SheafPolynomialModel X T n e) :=
  read (LocallyFreePolynomialModels.ofBounded A) ⟶ read (LocallyFreePolynomialModels.ofBounded B)

/-- Reading is a bijection for all heterogeneous arrows in Part 3. -/
def comparisonTablesEquiv (A : SheafPolynomialModel X T m d) (B : SheafPolynomialModel X T n e) :
    SheafPolynomialHom A B ≃ ComparisonTables A B :=
  (LocallyFreePolynomialModels.boundedHomEquiv A B).trans
    (equivalence X T).fullyFaithfulFunctor.homEquiv

variable {A : SheafPolynomialModel X T m d} {B : SheafPolynomialModel X T n e}

/-- Every component is the given sheaf map, also across different rank conditions. -/
theorem comparisonTablesEquiv_onSort (H : SheafPolynomialHom A B) (s) :
    onSort (comparisonTablesEquiv A B H) s = H.onSort s :=
  reading_onSort (LocallyFreePolynomialModels.boundedHomEquiv A B H) s

/-- The recovered heterogeneous comparison acts by its actual table readings. -/
theorem comparisonTablesEquiv_symm_onSort (H : ComparisonTables A B) (s) :
    ((comparisonTablesEquiv A B).symm H).onSort s = onSort H s := by
  rw [← comparisonTablesEquiv_onSort, Equiv.apply_symm_apply]

/-- Restrict an arbitrary comparison to a new base with the original endpoint bounds. -/
def comparisonPullback (f : Y ⟶ X) (H : ComparisonTables A B) :
    ComparisonTables (A.pullback f) (B.pullback f) :=
  comparisonTablesEquiv _ _ (((comparisonTablesEquiv A B).symm H).pullback f)

/-- Each restricted sort is given by the pulled linear map itself. -/
theorem comparisonPullback_onSort (f : Y ⟶ X) (H : ComparisonTables A B) (s) :
    onSort (comparisonPullback f H) s = (Scheme.Modules.pullback f).map (onSort H s) := by
  rw [comparisonPullback, comparisonTablesEquiv_onSort, ← comparisonTablesEquiv_symm_onSort H]
  rfl

/-- All compatible original comparison graphs descend to a unique global comparison.
The inputs include only the local preservation tests and the module overlap equations. -/
theorem comparison_gluing_of_fppf (cover : FppfCover.{u,v} X)
    (L : ∀ i, ComparisonTables (A.pullback (cover.f i)) (B.pullback (cover.f i)))
    (compatible : ∀ s {W : Scheme.{u}} (q : W ⟶ X) {i j : cover.I₀}
      (p : W ⟶ cover.X i) (r : W ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map (onSort (L i) s) ≫
          canonicalModuleTransition cover (B.str.carrier s)
            (B.carrierRank s).1.quasiCoherent q p r hp hr =
        canonicalModuleTransition cover (A.str.carrier s)
            (A.carrierRank s).1.quasiCoherent q p r hp hr ≫
          (Scheme.Modules.pullback r).map (onSort (L j) s)) :
    ∃! H : ComparisonTables A B, ∀ i, comparisonPullback (cover.f i) H = L i := by
  let K (i : cover.I₀) :=
    (comparisonTablesEquiv (A.pullback (cover.f i)) (B.pullback (cover.f i))).symm (L i)
  obtain ⟨H, recovers, unique⟩ := SheafPolynomialHom.existsUnique_of_fppf cover K (by
    intro s W q i j p r hp hr
    simp only [K, comparisonTablesEquiv_symm_onSort]
    exact compatible s q p r hp hr)
  refine ⟨comparisonTablesEquiv A B H, ?_, ?_⟩
  · intro i
    rw [comparisonPullback, Equiv.symm_apply_apply, recovers]
    exact Equiv.apply_symm_apply _ _
  · intro J h
    apply (comparisonTablesEquiv A B).symm.injective
    rw [Equiv.symm_apply_apply]
    apply unique
    intro i
    exact ((comparisonTablesEquiv _ _).eq_symm_apply).mpr (h i)

section Equations

open CategoryTheory.Pseudofunctor

variable {σ : Signature.{u}} [IsEmpty σ.Rel] [IsEmpty σ.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation σ) (rank : σ.SortType → ℕ)
  (degree : SheafPolynomialDegreeBounds σ)

/-- On equational models every fppf descent datum of original models and
transitions is recovered by a global bounded table, with the full Hom. -/
def fppfEquivalence (cover : FppfCover.{u,v} X) :
    Bounded X (equationTheory E) rank degree ≌
      FppfPolynomialDescentData (equationTheory E) rank degree cover :=
  (boundedEquivalence X (equationTheory E) rank degree).trans
    (fppfPolynomialComparisonEquivalence E rank degree cover)

/-- The corresponding Zariski gluing uses the given opens and all their transitions. -/
def openEquivalence (cover : Scheme.OpenCover.{v} X) :
    Bounded X (equationTheory E) rank degree ≌
      (sheafPolynomialModelsPseudofunctor (equationTheory E) rank degree).DescentData cover.f :=
  (boundedEquivalence X (equationTheory E) rank degree).trans
    (zariskiPolynomialComparisonEquivalence E rank degree cover)

/-- Every chart comparison is precisely the pullback of the original assembled map. -/
theorem fppfEquivalence_map (cover : FppfCover.{u,v} X)
    {G K : Bounded X (equationTheory E) rank degree} (H : G ⟶ K) (i : cover.I₀) :
    (((fppfEquivalence E rank degree cover).functor.map H).hom i) =
      (boundedMap H).pullback (cover.f i) :=
  fppfPolynomialComparisonEquivalence_map E rank degree cover (boundedMap H) i

end Equations

end

end SHIGURE.Reconstruction.SheafPolynomial.ModelTable
