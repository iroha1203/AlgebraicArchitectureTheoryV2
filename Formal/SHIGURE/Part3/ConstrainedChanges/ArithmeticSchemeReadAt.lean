import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSchemeFiberHom

/-! # Changing presentation at the specified fixed endpoint

## Implementation notes

Lift the original arrow before applying any evaluation. The original
triangle follows by the Hom bijection without recomputing vertex data.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory CategoryTheory.Limits

variable {X Y M : Type*} [Groupoid X] [Groupoid Y] [Category* M]
  (e : X ≌ Y) (F : Y ⥤ M) (b : M)

/-- Read the original endpoint via the actual equality of edge functors. -/
def readAt {J : X ⥤ M} (h : e.functor ⋙ F = J) : EndpointFiber J b ⥤ EndpointFiber F b := by
  subst J
  exact candidateEndpointComparison e F b

/-- Objectwise invertibility follows by lifting the same diagram at its
specified index, without choosing a new isomorphism class representative. -/
theorem readAt_bijective (bij : Function.Bijective e.functor.obj)
    {J : X ⥤ M} (h : e.functor ⋙ F = J) :
    Function.Bijective (readAt e F b h).obj := by
  subst J
  constructor
  · rintro ⟨x, y, i⟩ ⟨x', y', j⟩ a
    have hx : x = x' := bij.1 (congrArg CategoricalPullback.fst a)
    subst x'
    change CategoricalPullback.mk (e.functor.obj x) y i =
      (⟨e.functor.obj x, y', j⟩ : EndpointFiber F b) at a
    cases a
    rfl
  · rintro ⟨y, z, i⟩
    obtain ⟨x, rfl⟩ := bij.2 y
    exact ⟨⟨x, z, i⟩, rfl⟩

/-- Fixed-endpoint equivalence used in Corollary 8.9 on all comparisons. -/
def readAtEquivalence (bij : Function.Bijective e.functor.obj)
    {J : X ⥤ M} (h : e.functor ⋙ F = J) : EndpointFiber J b ≌ EndpointFiber F b := by
  let ff : (readAt e F b h).FullyFaithful := by
    subst J
    exact endpointReadFullyFaithful e F b
  letI : (readAt e F b h).IsEquivalence := {
    full := ff.full
    faithful := ff.faithful
    essSurj := ⟨fun y => by
      obtain ⟨x, rfl⟩ := (readAt_bijective e F b bij h).2 y
      exact ⟨x, ⟨Iso.refl _⟩⟩⟩ }
  exact (readAt e F b h).asEquivalence

/-- The comparison keeps the specified identification up to the equality
of the two presentations of its source. -/
theorem readAt_obj (bij : Function.Bijective e.functor.obj)
    {J : X ⥤ M} (h : e.functor ⋙ F = J) (x : EndpointFiber J b) :
    (readAtEquivalence e F b bij h).functor.obj x =
      ⟨e.functor.obj x.fst, x.snd, eqToIso (Functor.congr_obj h x.fst) ≪≫ x.iso⟩ := by
  subst J
  change (candidateEndpointComparison e F b).obj x = _
  simp [candidateEndpointComparison]

end SHIGURE.ConstrainedChanges.DiagramLaws
