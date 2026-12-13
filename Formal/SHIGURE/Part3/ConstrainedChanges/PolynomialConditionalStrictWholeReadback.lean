import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalCandidateStrictIdentification

/-! # Literal recovery of the independent fixed record from its strict display -/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits SemanticChanges

/-- Collapse of the chosen strict representative restores the whole original
fixed record, including the given isomorphism and its inverse. -/
theorem strictEndpointPresentation_recover_obj
    {C A : Type*} [Groupoid C] [Category A] (change : C ⥤ ChangeGroupoid A)
    (side : EndpointChoice) (fixed : ModelGroupoid A) (x : RecordEndpointFiber change side fixed) :
    let strict := strictEndpointPresentation change side fixed
    strict.functor.obj (strict.inverse.obj x) = x := by
  let strict := strictEndpointPresentation change side fixed
  let identity : C ≌ C := CategoryTheory.Equivalence.refl
  let candidate : EndpointFiber (identity.functor ⋙ (change ⋙ side.functor A)) fixed :=
    ⟨x.fst, x.snd, x.iso⟩
  have identification := candidateStrictPresentation_identification identity change side fixed candidate
  exact congrArg (fun α : (side.functor A).obj (change.obj x.fst) ≅ fixed =>
    (⟨x.fst, x.snd, α⟩ : RecordEndpointFiber change side fixed)) identification

/-- The chosen strictification carries the original record comparison
itself. The conjugation acts on the displayed arrow component. -/
theorem strictEndpointPresentation_inverse_map_record
    {C A : Type*} [Groupoid C] [Category A] (change : C ⥤ ChangeGroupoid A)
    (side : EndpointChoice) (fixed : ModelGroupoid A)
    {x y : RecordEndpointFiber change side fixed} (f : x ⟶ y) :
    ((strictEndpointPresentation change side fixed).inverse.map f).hom.fst.fst = f.fst := by
  change (𝟙 _ ≫ f.fst ≫ 𝟙 _) = f.fst
  simp only [Category.id_comp, Category.comp_id]

/-- Discreteness makes the comparison iso unique once record and witness agree, yielding literal
recovery in Corollary 8.9. -/
private theorem evaluatedFiber_ext {C E : Type*} [Groupoid C] (evaluation : C ⥤ Discrete E)
    (V : Set E) {x y : EvaluatedFiber evaluation V} (record : x.fst = y.fst) (witness : x.snd = y.snd) : x = y := by
  rcases x with ⟨a, v, h⟩
  rcases y with ⟨b, w, k⟩
  dsimp at record witness
  subst b
  subst w
  exact congrArg (fun i => (⟨a, v, i⟩ : EvaluatedFiber evaluation V))
    (Iso.ext (Subsingleton.elim h.hom k.hom))

/-- Strictify and collapse an independently given conditional solution.
The original whole fixed record and the exact value witness are recovered. -/
theorem strictEvaluatedPresentation_recover_obj
    {C A E : Type*} [Groupoid C] [Category A] (change : C ⥤ ChangeGroupoid A)
    (side : EndpointChoice) (fixed : ModelGroupoid A)
    (evaluation : RecordEndpointFiber change side fixed ⥤ Discrete E) (V : Set E)
    (x : EvaluatedFiber evaluation V) :
    let strict := evaluatedPresentation (strictEndpointPresentation change side fixed) evaluation V
    strict.functor.obj (strict.inverse.obj x) = x :=
  evaluatedFiber_ext evaluation V (strictEndpointPresentation_recover_obj change side fixed x.fst) rfl

/-- The original comparison component of a strictified conditional map
is exactly the independently given comparison. -/
theorem strictEvaluatedPresentation_inverse_map_record
    {C A E : Type*} [Groupoid C] [Category A] (change : C ⥤ ChangeGroupoid A)
    (side : EndpointChoice) (fixed : ModelGroupoid A)
    (evaluation : RecordEndpointFiber change side fixed ⥤ Discrete E) (V : Set E)
    {x y : EvaluatedFiber evaluation V} (f : x ⟶ y) :
    let strict := evaluatedPresentation (strictEndpointPresentation change side fixed) evaluation V
    (strict.inverse.map f).fst.hom.fst.fst = f.fst.fst :=
  strictEndpointPresentation_inverse_map_record change side fixed f.fst

end SHIGURE.ConstrainedChanges
