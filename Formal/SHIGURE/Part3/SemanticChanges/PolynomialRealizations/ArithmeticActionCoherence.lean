import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticActionMap
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticComparisonCoherence

/-! # Strict coefficient change on the arithmetic basis action

The comparison equivalence is the identity on the underlying changes.
Its faithfulness reflects equality of the recovered basis labels for every
pair of changes.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open CategoryTheory

/-- Faithfulness reflects the arrow equations once the objects have been identified. -/
private theorem cancelComparisonFunctor {X Y Z : Type*} [Category X] [Category Y] [Category Z]
    (J : Y ⥤ Z) [J.Faithful] (inj : Function.Injective J.obj)
    {F G : X ⥤ Y} (e : F ⋙ J = G ⋙ J) : F = G := by
  refine CategoryTheory.Functor.ext (fun p => inj (Functor.congr_obj e p)) (h_map := ?_)
  intro p q f
  apply J.map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom e f

variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  {J₀ J₁ : Type u} (L₀ : J₀ → ArithmeticEquation R sig₀) (L₁ : J₁ → ArithmeticEquation R sig₁)
  {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']
  [Algebra R S] [Algebra R S'] [Algebra R S'']

local notation "J" => arithmeticActionEquivalence E₀ E₁ d₀ d₁ D L₀ L₁
local notation "B" => arithmeticComparisonMap E₀ E₁ d₀ d₁ D L₀ L₁
local notation "A" => arithmeticActionMap E₀ E₁ d₀ d₁ D L₀ L₁

/-- Identity coefficient change fixes each change and each pair of acting bases. -/
theorem arithmeticActionMap_id (S : Type u) [CommRing S] [Algebra R S] :
    A (AlgHom.id R S) = 𝟭 (ArithmeticAction E₀ E₁ d₀ d₁ D L₀ L₁ S) := by
  apply cancelComparisonFunctor (J S).functor (fun ⦃_ _⦄ e => e)
  rw [arithmeticActionMap_comm, arithmeticComparisonMap_id, Functor.comp_id, Functor.id_comp]

/-- Proposition 7.9(4) for the right action: the same basis labels are recovered
along either path through a tower of test algebras. -/
theorem arithmeticActionMap_comp (g : S →ₐ[R] S') (h : S' →ₐ[R] S'') :
    A g ⋙ A h = A (h.comp g) := by
  apply cancelComparisonFunctor (J S'').functor (fun ⦃_ _⦄ e => e)
  calc
    (A g ⋙ A h) ⋙ (J S'').functor = A g ⋙ (J S').functor ⋙ B h :=
      congrArg (fun F => A g ⋙ F) (arithmeticActionMap_comm E₀ E₁ d₀ d₁ D L₀ L₁ h)
    _ = ((J S).functor ⋙ B g) ⋙ B h :=
      congrArg (fun F => F ⋙ B h) (arithmeticActionMap_comm E₀ E₁ d₀ d₁ D L₀ L₁ g)
    _ = (J S).functor ⋙ B (h.comp g) :=
      congrArg (fun F => (J S).functor ⋙ F) (arithmeticComparisonMap_comp E₀ E₁ d₀ d₁ D L₀ L₁ g h)
    _ = A (h.comp g) ⋙ (J S'').functor :=
      (arithmeticActionMap_comm E₀ E₁ d₀ d₁ D L₀ L₁ (h.comp g)).symm

end SHIGURE.PolynomialRealizations
