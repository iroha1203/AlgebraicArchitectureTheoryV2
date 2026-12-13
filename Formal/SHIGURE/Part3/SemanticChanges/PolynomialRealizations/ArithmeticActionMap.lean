import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticComparisonMap

/-! # Reconstructing the full action after a coefficient change -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open CategoryTheory

variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  {J₀ J₁ : Type u} (L₀ : J₀ → ArithmeticEquation R sig₀) (L₁ : J₁ → ArithmeticEquation R sig₁)

variable {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']
  [Algebra R S] [Algebra R S'] [Algebra R S'']

variable (g : S →ₐ[R] S')

local notation "J" => arithmeticActionEquivalence E₀ E₁ d₀ d₁ D L₀ L₁
local notation "B" => arithmeticComparisonMap E₀ E₁ d₀ d₁ D L₀ L₁

/-- Use the fully faithful reconstruction to transport every action arrow. -/
def arithmeticActionMap :
    ArithmeticAction E₀ E₁ d₀ d₁ D L₀ L₁ S ⥤ ArithmeticAction E₀ E₁ d₀ d₁ D L₀ L₁ S' where
  obj p := ArithmeticMovingPoint.mapTestAlgebra E₀ E₁ d₀ d₁ D L₀ L₁ p g
  map f := (J S').functor.preimage ((B g).map ((J S).functor.map f))
  map_id p := by
    apply (J S').functor.map_injective
    rw [Functor.map_preimage, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact (B g).map_id _
  map_comp f h := by
    apply (J S').functor.map_injective
    rw [Functor.map_preimage, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      Functor.map_preimage, Functor.map_preimage]

/-- The recovered action arrow is the original basis pair mapped entry by entry,
with exactly the prescribed reindexing of the fixed data. -/
theorem arithmeticActionMap_read
    {p q : ArithmeticAction E₀ E₁ d₀ d₁ D L₀ L₁ S} (f : p ⟶ q) :
    ((arithmeticActionMap E₀ E₁ d₀ d₁ D L₀ L₁ g).map f).hom =
      NaturalLinearComparison.reindexAction (MovingFixedData.baseChange_algebraMap E₀ E₁ D g)
        (NaturalLinearComparison.baseChangeActionWitness f.hom g.toRingHom) := by
  apply (basisComparisonHomEquiv _ _).injective
  have h := (J S').functor.map_preimage ((B g).map ((J S).functor.map f))
  have e := NaturalLinearComparison.ofActionWitness_reindex
    (MovingFixedData.baseChange_algebraMap E₀ E₁ D g)
    (NaturalLinearComparison.baseChangeActionWitness f.hom g.toRingHom)
  rw [NaturalLinearComparison.ofActionWitness_baseChange] at e
  exact (congrArg (fun z => z.hom) h).trans e.symm

/-- The square of the full groupoids in Proposition 7.9(2,4) commutes as functors. -/
theorem arithmeticActionMap_comm :
    arithmeticActionMap E₀ E₁ d₀ d₁ D L₀ L₁ g ⋙ (J S').functor = (J S).functor ⋙ B g := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (h_map := ?_)
  intro p q f
  exact (J S').functor.map_preimage ((B g).map ((J S).functor.map f))

end SHIGURE.PolynomialRealizations
