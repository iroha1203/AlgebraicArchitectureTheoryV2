import Formal.SHIGURE.Part4.DoubleDescent.ProductNervePolynomial
import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsEquations

/-! # Coefficient tests for bounded polynomial families in Theorem 10.6

## Implementation notes

The arithmetic Laws of Proposition 7.9 can be evaluated on the original
chart models before testing their transitions. Keeping the raw family
as the target of the descent isomorphism lets the recovery formula use
every compatible linear map without choosing new chart representatives.
-/

noncomputable section
namespace SHIGURE.PolyCover
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open CoeffPairs.Nerve Transition.Family
universe w u v
variable {I : Type w} {σ : I → Signature.{u}} [∀ i, IsEmpty (σ i).Rel]
  [∀ i, IsEmpty (σ i).Partial] {J : I → Type u}
  (E : ∀ i, J i → ActualPolynomialEquation (σ i)) (rank : ∀ i, (σ i).SortType → ℕ)
  (d : ∀ i, SheafPolynomialDegreeBounds (σ i)) {X : Scheme.{u}} (U : FppfCover.{u,v} X)
  {R : Type u} [CommRing R] {K : I → Type u} (c : R →+* Γ(X, ⊤))
  (L : ∀ i, K i → ArithmeticEquation R (σ i))

local notation "srcs" => (fun i : I => source (models (E i) (rank i) (d i)) U.f)
local notation "tgts" => (fun i : I => target (models (E i) (rank i) (d i)) U.f)
local notation "accepted" => (Transition.Family.valid srcs tgts
  (fun i => nerve (E i) (rank i) (d i) U c (L i)))

/-- The original polynomial comparison tests the two equations of Definition 10.4
and the given arithmetic Laws on the very same charts at each context. -/
theorem coefficientFamily_valid_iff (A : Transition.Family.Raw srcs tgts) :
    accepted A ↔ ∀ i, (equations (models (E i) (rank i) (d i)) U.f).valid
      ((atIndex srcs tgts i).obj A) ∧
      ∀ a, arithmeticModelProperty (E i) (rank i) (d i)
        ((U.f a).appTop.hom.comp c) (L i) (A.obj i a) := by
  constructor
  · intro h i
    obtain ⟨unitTriple, laws⟩ := h i
    exact ⟨(equations_iff (models (E i) (rank i) (d i)) U.f _).mpr unitTriple, laws⟩
  · intro h i
    exact ⟨(equations_iff (models (E i) (rank i) (d i)) U.f _).mp (h i).1, (h i).2⟩

/-- Necessity in the coefficient step of Theorem 10.6 for the restricted
models of Theorem 10.3, with scalars pulled back along each cover map. -/
theorem coefficientFamily_tests
    (M : (∀ i, (arithmeticModelProperty (E i) (rank i) (d i) c (L i)).FullSubcategory)) :
    let A := ((coefficientFamily E rank d U c L).obj M).obj
    ∀ i, (equations (models (E i) (rank i) (d i)) U.f).valid
      ((atIndex srcs tgts i).obj A) ∧
      ∀ a, arithmeticModelProperty (E i) (rank i) (d i)
        ((U.f a).appTop.hom.comp c) (L i) (A.obj i a) :=
  (coefficientFamily_valid_iff E rank d U c L _).mp
    ((coefficientFamily E rank d U c L).obj M).property

/-- Sufficiency in the coefficient step of Theorem 10.6. The isomorphism
identifies the given transitions, and every compatible map into this family
has a unique global lift relative to that identification. -/
theorem coefficientFamily_recover (A : Transition.Family.Raw srcs tgts)
    (h : ∀ i, (equations (models (E i) (rank i) (d i)) U.f).valid
      ((atIndex srcs tgts i).obj A) ∧
      ∀ a, arithmeticModelProperty (E i) (rank i) (d i)
        ((U.f a).appTop.hom.comp c) (L i) (A.obj i a)) :
    ∃ M : (∀ i, (arithmeticModelProperty (E i) (rank i) (d i) c (L i)).FullSubcategory),
      ∃ e : ((coefficientFamily E rank d U c L).obj M).obj ≅ A,
      ∀ (N : (∀ i, (arithmeticModelProperty (E i) (rank i) (d i) c (L i)).FullSubcategory))
          (f : ((coefficientFamily E rank d U c L).obj N).obj ⟶ A),
        ∃! g : N ⟶ M, ((coefficientFamily E rank d U c L).map g).hom ≫ e.hom = f := by
  letI := coefficientFamily_equiv E rank d U c L
  let B : (accepted).FullSubcategory := ⟨A, (coefficientFamily_valid_iff E rank d U c L A).mpr h⟩
  let M := (coefficientFamily E rank d U c L).objPreimage B
  let F := coefficientFamily E rank d U c L ⋙ (accepted).ι
  let e : F.obj M ≅ A :=
    (accepted).ι.mapIso ((coefficientFamily E rank d U c L).objObjPreimageIso B)
  refine ⟨M, e, ?_⟩
  intro N f
  change ∃! g : N ⟶ M, F.map g ≫ e.hom = f
  obtain ⟨g, hg⟩ := F.map_surjective (X := N) (Y := M) (f ≫ e.inv)
  have eq : F.map g ≫ e.hom = f := by
    rw [hg, Category.assoc, e.inv_hom_id, Category.comp_id]
  exact ⟨g, eq, fun k hk => F.map_injective ((cancel_mono e.hom).mp (hk.trans eq.symm))⟩

end SHIGURE.PolyCover
