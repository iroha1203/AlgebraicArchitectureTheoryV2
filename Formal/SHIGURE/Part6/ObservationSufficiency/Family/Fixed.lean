import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Moving

/-! # Input isomorphisms at fixed coefficients

## Implementation notes

In Construction 20.5 the realization is an ordinary input functor. At fixed
coefficients it gives the right comparison in the marked pullback by the inverse
of its action on an input isomorphism. The model pseudofunctor is constant.
For varying admissibility rules the record pseudofunctor keeps its own coherent
unit and compositor. For fixed rules the constant record family gives componentwise
composition and the simpler transport law without a β factor.
-/

universe b h v u w m k

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory CategoryTheory.Pseudofunctor SHIGURE.ConstrainedChanges

/-- The constant family at fixed coefficients, obtained from the ordinary
constant functor so every action on records and arrows is the identity. -/
def constant (U : Type b) [Category.{h} U] (C : Type u) [Category.{v} C] :
    Pseudofunctor (LocallyDiscrete U) Cat.{v,u} :=
  ((Functor.const U).obj (Cat.of C)).toPseudoFunctor'

variable {U : Type b} [Category.{h} U] [IsGroupoid U]
  {M : Type m} [Category.{w} M]

section Moving

variable (T : Pseudofunctor (LocallyDiscrete U) Cat.{v,u})
  [∀ a : U, IsGroupoid (T.obj ⟨a⟩)] (P : FamilyComparison T (constant U M)) (a : U ⥤ M)

/-- Construction 20.5 for moving rules. The `FamilyComparison` supplies the
natural endpoint β with its unit and composite comparisons. The ordinary
input functor gives both coherence equations of the input point. -/
def moving : Records U where
  changes := T
  groupoid i := inferInstanceAs (IsGroupoid (T.obj ⟨i⟩))
  models := constant U M
  endpoint := P
  input := a.obj
  mark τ := (a.mapIso (asIso τ)).symm
  unit i := by
    change a.map (inv (𝟙 i)) ≫ 𝟙 _ = 𝟙 _
    simp
  comp τ σ := by
    change a.map (inv (τ ≫ σ)) ≫ 𝟙 _ = a.map (inv σ) ≫ a.map (inv τ)
    simp

/-- Equation (20.2a) uses exactly `β`, the old identification and the
input functor in the moving-rule case. -/
theorem moving_carryIso {i j : U} (τ : i ⟶ j) (c : T.obj ⟨i⟩)
    (α : (P.app i).obj c ≅ a.obj i) :
    (moving T P a).carryIso τ c α =
      (P.naturality τ).app c ≪≫ α ≪≫ a.mapIso (asIso τ) := rfl

end Moving

section Fixed

variable {C : Type u} [Category.{v} C] (P : C ⥤ M)

/-- For one fixed admissibility rule the endpoint square is the identity,
independently of how the input functor acts on automorphisms. -/
def fixedEndpoint (U : Type b) [Category.{h} U] :
    FamilyComparison (constant U C) (constant U M) where
  app _ := P
  naturality _ := Iso.refl _
  unit i x := by
    change 𝟙 (P.obj x) ≫ 𝟙 _ = P.map (𝟙 x)
    simp
  composition _ _ x := by
    change 𝟙 (P.obj x) ≫ 𝟙 _ = P.map (𝟙 x) ≫ 𝟙 _ ≫ 𝟙 _
    simp

variable [IsGroupoid C] (a : U ⥤ M)

/-- Construction 20.5 for the fixed rule with chosen endpoint P. -/
def fixed : Records U :=
  letI : ∀ i : U, IsGroupoid ((constant U C).obj ⟨i⟩) := fun _ =>
    inferInstanceAs (IsGroupoid C)
  moving (constant U C) (fixedEndpoint P U) a

/-- The endpoint identification at fixed rules is postcomposed by the
given input functor, exactly as in the first form of (20.2a). -/
theorem fixed_carryIso {i j : U} (τ : i ⟶ j) (c : C) (α : P.obj c ≅ a.obj i) :
    (fixed P a).carryIso τ c α = α ≪≫ a.mapIso (asIso τ) := by
  apply Iso.ext
  exact Category.id_comp _

/-- Primitive evaluation at fixed rules. No transport or comparison of
solutions is supplied. The two hypotheses are precisely invariance over
one input and the fixed-rule form of (20.2a). -/
def fixedEvaluation (E : U ⥤ Type k) (V : Subfunctor E)
    (read : ∀ i : U, (c : C) → (P.obj c ≅ a.obj i) → E.obj i)
    (invariant : ∀ (i : U) {c d : C} (γ : c ⟶ d) (α : P.obj c ≅ a.obj i)
      (α' : P.obj d ≅ a.obj i), P.map γ ≫ α'.hom = α.hom → read i c α = read i d α')
    (transport : ∀ {i j : U} (τ : i ⟶ j) (c : C) (α : P.obj c ≅ a.obj i),
      read j c (α ≪≫ a.mapIso (asIso τ)) = E.map τ (read i c α)) :
    Evaluation (fixed P a) where
  values := E
  allowed := V
  read := read
  invariant := invariant
  natural {i j} τ c α := by
    rw [fixed_carryIso]
    exact transport τ c α

variable (A : Evaluation.{b,h,v,u,w,m,k} (fixed P a))

/-- The fixed-rule morphisms of Construction 20.5 are the actual pairs
`(τ,γ)` with the endpoint square and the value transport equation. -/
def fixedComparisons (x y : A.Total) : (x ⟶ y) ≃ Σ τ : x.base ⟶ y.base,
    {γ : x.fiber.fst.fst ⟶ y.fiber.fst.fst //
      P.map γ ≫ y.fiber.fst.iso.hom = x.fiber.fst.iso.hom ≫ a.map τ ∧
      y.fiber.snd.as.val = A.values.map τ x.fiber.snd.as.val} :=
  (A.comparisons x y).trans (Equiv.sigmaCongrRight fun τ =>
    Equiv.subtypeEquivRight (fun γ => by
      rw [fixed_carryIso]
      rfl))

/-- Fixed-rule comparisons have the identity of the underlying record
as their second component over the identity input. -/
theorem fixed_id_record (x : A.Total) :
    (𝟙 x : x ⟶ x).fiber.fst.fst = 𝟙 x.fiber.fst.fst := rfl

/-- At fixed rules composition on the record arrows is componentwise. -/
theorem fixed_comp_record {x y z : A.Total} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).fiber.fst.fst = f.fiber.fst.fst ≫ g.fiber.fst.fst :=
  Category.id_comp _

/-- The first form of (20.2a) gives the stipulated input transport.
The record is unchanged and the comparison in the total category is
the identity on that record. -/
theorem fixed_push (x : A.Total) {j : U} (τ : x.base ⟶ j) :
    (push x τ).fiber.fst.fst = x.fiber.fst.fst ∧
    (push x τ).fiber.fst.iso = x.fiber.fst.iso ≪≫ a.mapIso (asIso τ) ∧
    (push x τ).fiber.snd.as.val = A.values.map τ x.fiber.snd.as.val ∧
    (pushHom x τ).fiber.fst.fst = 𝟙 x.fiber.fst.fst :=
  ⟨rfl, fixed_carryIso P a τ _ _, rfl, rfl⟩

end Fixed

end SHIGURE.SolutionFamily
