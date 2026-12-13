import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointWordSection
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRestrictedWordSolution

/-! # Detecting a loop after restriction and evaluation

## Implementation notes

Lift the comparison of the chosen word with its original fixed
identification. Its image is detected by the independent restriction
through the natural comparison, with no faithfulness assumption.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {A P C M : Type*} [Groupoid A] [Groupoid P] [Groupoid C] [Category M]
  (e : P ≌ C) {F : C ⥤ M} {a : M} (S : A ⥤ EndpointFiber F a)

local notation "records" => (S ⋙ CategoricalPullback.π₁ _ _)
local notation "forgetW" => CategoricalPullback.π₂ e.functor records

variable {P' C' M' : Type*} [Groupoid P'] [Groupoid C'] [Category M']
  (e' : P' ≌ C') (K : P ⥤ P') (L : C ⥤ C')
  (q : K ⋙ e'.functor ≅ e.functor ⋙ L)
  {F' : C' ⥤ M'} {b : M'} (R : A ⥤ EndpointFiber F' b)
  (read : R ⋙ CategoricalPullback.π₁ _ _ = S ⋙ CategoricalPullback.π₁ _ _ ⋙ L)

open PolynomialCandidateIndexedExecution

variable {Z Z' : Type*} (ev : EndpointFiber F a ⥤ Discrete Z)
    (ev' : EndpointFiber F' b ⥤ Discrete Z')
    (r : Z → Z') (V : Set Z) (V' : Set Z') (keep : ∀ x, x ∈ V → r x ∈ V')
    (natural : R ⋙ ev' ≅ (S ⋙ ev) ⋙ Discrete.functor (fun x : Z => Discrete.mk (r x)))
local notation "source" => (forgetW ⋙ S ⋙ ev)
local notation "X" => restrictedEndpointWord e S e' K L q R read
local notation "κ" => restrictedEndpointWordComparison e S e' K L q R read
local notation "compare" => candidateEndpointComparison e' F' b

/-- The comparison on a presented solution of (8.1) lies over
the specified original loop and remains nonidentity under the
given functor on solutions. -/
def DetectsWordLoop {B : Type*} [Category B] (T : EvaluatedFiber source V ⥤ B)
    {x : A} (f : x ⟶ x) : Prop :=
  ∃ (y : EvaluatedFiber source V) (g : y ⟶ y) (h : y.fst.snd = x),
    eqToHom h.symm ≫ g.fst.snd ≫ eqToHom h = f ∧ T.map g ≠ 𝟙 _

/-- Corollary 8.9. Any allowed loop detected after restriction of
the independent record is also detected on the restricted word
after imposing the specified subset of values. -/
theorem restrictedWordSolution_loop (x : A) (f : x ⟶ x) (ne : R.map f ≠ 𝟙 _)
    (ok : (ev.obj (S.obj x)).as ∈ V) :
    DetectsWordLoop e S ev V
      (restrictedWordSolution e S e' K L q R read ev ev' r V V' keep natural) f := by
  let w := endpointWordSection e S
  let z := w.obj x
  let y : EvaluatedFiber source V := ⟨z, ⟨⟨(ev.obj (S.obj x)).as, ok⟩⟩, Iso.refl _⟩
  let g := evaluatedHomEquiv source V y y (w.map f)
  refine ⟨y, g, rfl, ?_, ?_⟩
  · simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl
  intro h
  have hh : (X).map (w.map f) = 𝟙 _ := congrArg (fun t => t.fst) h
  have law := (κ).hom.naturality (w.map f)
  change (compare).map ((X).map (w.map f)) ≫ (κ).hom.app z =
    (κ).hom.app z ≫ R.map f at law
  rw [hh, (compare).map_id, Category.id_comp] at law
  exact ne ((cancel_epi ((κ).hom.app z)).mp (law.symm.trans (Category.comp_id _).symm))

end SHIGURE.ConstrainedChanges
