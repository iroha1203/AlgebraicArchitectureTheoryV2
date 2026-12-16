import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderExample
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderUniqueness

/-! # The finite induction on the diagonal of the two labels of Example 10.5 -/

noncomputable section
namespace SHIGURE.Transition.FiniteOrder.Example
open CategoryTheory AlgebraicGeometry Copying MixedSquare.Example Residual
variable (S : Scheme.{0})

attribute [local instance] emptyRest

/-- The diagonal before and after descent. -/
inductive State : Type → Type 1 where
  /-- The single diagonal. -/
  | start : State Unit
  /-- After gluing. -/
  | finish : State (Rest ())

/-- The diagonal can be removed exactly once. -/
def remove : {I : Type} → State I → (i : I) → State (Rest i)
  | _, .start, () => .finish
  | _, .finish, i => isEmptyElim i

/-- The original restriction on the final chart. -/
def last : ZariskiSheaf S ⥤ (diagram S (Rest ())).Local :=
  emptyComparison (fun _ => (test S).valid) (diagram S (Rest ())).face

/-- Restriction to the diagonal and restriction to the final chart. -/
def restriction : {I : Type} → State I → (ZariskiSheaf S ⥤ (diagram S I).Local)
  | _, .start => last S ⋙ (step S (insert S)).extend (effective S)
  | _, .finish => last S

/-- A finite system whose only nonempty state has one diagonal. -/
def system : System (ZariskiSheaf S) State where
  diagram {I} _ := diagram S I
  restrict := restriction S
  remove := remove
  step
    | .start, () => step S (insert S)
    | .finish, i => isEmptyElim i
  effective
    | .start, () => effective S
    | .finish, i => isEmptyElim i
  exchange
    | .start, () => ⟨Iso.refl _, fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm⟩
    | .finish, i => isEmptyElim i
  unit
    | .start, h => (h.false ()).elim
    | .finish, _ => CategoryTheory.Equivalence.refl
  unitIso
    | .start, h => (h.false ()).elim
    | .finish, _ => Iso.refl _

/-- The order that actually removes the diagonal. -/
def order : Sequence Unit := .next () (.done emptyRest)

/-- The recursive output on the two labels with its prescribed marking. -/
def marked := (system S).recover State.start order (((system S).restrict State.start).obj (two S))

/-- The recovered labels admit a marked comparison to the original
ones. Swapping the original labels after comparison violates the marking. -/
theorem marked_contrast (x : S) :
    ∃ e : (marked S).obj ≅ two S,
      ((system S).restrict State.start).map e.hom = (marked S).localIso.hom ∧
      ((system S).restrict State.start).map (e.hom ≫ (swap S).hom) ≠ (marked S).localIso.hom := by
  let R := (system S).restrict State.start
  letI : ((system S).restrict State.start).IsEquivalence := (system S).restrict_equiv State.start order
  let B : Reconstruction.Lift R (R.obj (two S)) := ⟨two S, Iso.refl _⟩
  let e := (marked S).xi B
  have he : R.map e.hom = (marked S).localIso.hom := by
    exact (Category.comp_id _).symm.trans ((marked S).xi_comm B)
  refine ⟨e, he, fun h => ?_⟩
  apply swap_ne S x
  apply (cancel_epi e.hom).mp
  rw [Category.comp_id]
  exact R.map_injective (h.trans he.symm)

end SHIGURE.Transition.FiniteOrder.Example
