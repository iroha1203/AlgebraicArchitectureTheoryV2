import Formal.SHIGURE.Part1.PositiveTranslation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputNaturality

/-! # Retyping polynomial inputs in Setting 10.1

## Implementation notes

The coproduct runs over occurrences. A bijection of sorts would be too
restrictive for inclusions and would not identify the separate occurrences
of a repeated sort. Use the typed variable reindexing of Part I and the
coproduct reindexing isomorphism of mathlib.
-/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PolynomialRealizations

universe u
variable {S : Scheme.{u}} {I J : Type u} (g : I → J)

/-- Relabel the sorts in a profile without changing its set of positions. -/
def positions (Γ : List I) : (Σ i, Var Γ i) ≃ (Σ j, Var (Γ.map g) j) where
  toFun p := ⟨g p.1, p.2.mapSorts g⟩
  invFun p := Var.reindex g (C := fun _ => (Σ i, Var Γ i)) (fun {i} v => ⟨i, v⟩) p.2
  left_inv := by
    rintro ⟨i, v⟩
    simp only [Var.reindex_mapSorts]
  right_inv := by
    rintro ⟨j, v⟩
    refine Var.forall_mapSorts g (Γ := Γ) (P := fun {j} v =>
      (fun p : (Σ i, Var Γ i) => (⟨g p.1, p.2.mapSorts g⟩ : (Σ j, Var (Γ.map g) j)))
        (Var.reindex g (C := fun _ => (Σ i, Var Γ i)) (fun {i} w => ⟨i, w⟩) v) =
        ⟨j, v⟩) ?_ v
    intro i w
    exact congrArg (fun p : (Σ i, Var Γ i) => (⟨g p.1, p.2.mapSorts g⟩ : (Σ j, Var (Γ.map g) j)))
      (Var.reindex_mapSorts g (C := fun _ => (Σ i, Var Γ i)) (fun {i} z => ⟨i, z⟩) w)

/-- The induced comparison of actual input modules. -/
def atInputs (E : J → S.Modules) {Γ : List I} {Δ : List J} (e : Γ.map g = Δ) :
    polynomialInputModule (fun i => E (g i)) Γ ≅ polynomialInputModule E Δ := by
  subst Δ
  exact Limits.Sigma.reindex (positions g Γ) (fun p => E p.1)

/-- Relabelling a coproduct commutes with applying maps at each summand. -/
private theorem reindex_natural {A B : Type u} (e : A ≃ B) {E F : B → S.Modules}
    (m : ∀ j, E j ⟶ F j) :
    Limits.Sigma.map (fun p => m (e p)) ≫ (Limits.Sigma.reindex e F).hom =
    (Limits.Sigma.reindex e E).hom ≫ Limits.Sigma.map m := by
  apply Limits.Sigma.hom_ext
  intro p
  erw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_reindex_hom e F,
    Limits.Sigma.ι_reindex_hom_assoc e E, Limits.Sigma.ι_map]

/-- Coproduct transport commutes with arbitrary carrier maps. -/
theorem natural {E F : J → S.Modules} (m : ∀ j, E j ⟶ F j)
    {Γ : List I} {Δ : List J} (e : Γ.map g = Δ) :
    polynomialInputModuleMap (fun i => m (g i)) Γ ≫ (atInputs g F e).hom =
      (atInputs g E e).hom ≫ polynomialInputModuleMap m Δ := by
  subst Δ
  exact reindex_natural (positions g Γ) (fun p => m p.1)

end SHIGURE.PolyBridge
