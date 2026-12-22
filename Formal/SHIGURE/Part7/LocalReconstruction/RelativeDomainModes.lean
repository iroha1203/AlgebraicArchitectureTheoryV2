import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleFamilies
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainSpecified
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainEquationChange

/-! # Tensor submodule inputs for the relative reconstruction of Theorem 22.5

## Implementation notes

In Theorem 22.5 each fixed identification is invertible even when the
change itself is a noninvertible map. Use the inverse only to reflect
membership and definedness on marked components. This keeps every
ordinary change of Theorem 22.2a(1), including comparisons that increase
the partial domain. The three coefficient hypotheses use their own
category comparisons, so no further model equivalence is assumed.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.Relative.Modes

open CategoryTheory ConstrainedChanges SemanticChanges TensorRealization TensorDomains

section Rows

variable (R : Type u) [CommRing R] (σ : Signature.{u})

/-- The raw submodule diagrams, over which flat coefficients can vary freely. -/
def domains : Row (TensorDomainStructure.Diagrams R σ) :=
  Row.ofIso (Object.categoryIso R σ)

/-- The split mode over an arbitrary coefficient map. -/
def splitDomains : Row (Extension.SplitDiagrams R σ) :=
  Row.ofIso (Extension.splitIso R σ)

/-- At a marked endpoint, retain the whole change with all carrier components. -/
theorem domains_fixed (p : EndpointChoice)
    (a : ModelGroupoid (TensorDomainStructure.Diagrams R σ))
    (x : EndpointFiber (p.functor _) a) :
    (((domains R σ).fixed p a).functor.obj x).fst =
      (mapChanges (Object.reading R σ)).obj x.fst :=
  Changes.fixed_obj (Object.reading R σ) p a x

/-- Both source and target strictifications use the original comparison graphs. -/
theorem domains_strictify (p : EndpointChoice)
    (a : ModelGroupoid (TensorDomainStructure.Diagrams R σ))
    (x : EndpointFiber (p.functor _) a) :
    strictifyChange p ((Object.reading R σ).core.obj a) (((domains R σ).fixed p a).functor.obj x) =
      (mapChanges (Object.reading R σ)).obj (strictifyChange p a x) :=
  Changes.strictify (Object.reading R σ) p a x

/-- Any admissibility or evaluation test on unrestricted changes is reflected
by the induced reading on the arrow groupoid. -/
theorem domains_test (Q : Criteria (ChangeGroupoid (TensorDomainStructure.Diagrams R σ)))
    (x : ChangeGroupoid (TensorDomainStructure.Diagrams R σ)) :
    Q.objects.value x ↔
      (Q.read ((domains R σ).changes.exactReading
        ((domains R σ).changes_recovery (Object.reading_assembly R σ)))).objects.value
          ((mapChanges (Object.reading R σ)).obj x) :=
  (domains R σ).change_iff (Object.reading_assembly R σ) Q x

variable {k L : Type u} [CommRing k] [Algebra k R]

/-- All graph comparisons on diagrams satisfying the written Laws. -/
def equationDomains (laws : L → TensorLaw k σ) :
    Row (TensorDomainStructure.EquationModels R laws) :=
  Row.ofIso (Equations.modelIso laws R)

/-- The simultaneous Law and split tests use the given independent entries. -/
def splitEquationDomains (laws : L → TensorLaw k σ) :
    Row (Extension.SplitModels laws R) :=
  Row.ofIso (Extension.splitLawIso laws R)

/-- Relative inputs for the specified theory and all its admitted coefficient changes. -/
def specifiedDomains (P : TensorTheory.Specified.Presentation k) (B : CommAlgCat.{u} k) :
    Row (TensorTheory.Specified.Models P B) :=
  Row.ofIso (SpecifiedTables.modelIso P B)

end Rows

section Marks

variable {R : Type u} [CommRing R] {σ : Signature.{u}} {A B : Object R σ} (α : A ≅ B)

/-- A marked identification is invertible on the whole input, including sums. -/
private theorem input_cancel (Γ : List σ.SortType) (x : InputTensor R A.ordinary.assemble.carrier Γ) :
    Object.onInput α.inv.underlying Γ (Object.onInput α.hom.underlying Γ x) = x := by
  have q : α.hom.underlying ≫ α.inv.underlying = 𝟙 A.ordinary :=
    ((Object.forget R σ).mapIso α).hom_inv_id
  rw [← LinearMap.comp_apply, ← Object.onInput_comp, q, Object.onInput_id, LinearMap.id_apply]

/-- The output sort of a marked partial value is identified in both directions. -/
private theorem output_cancel (s : σ.SortType) (y : A.ordinary.assemble.carrier s) :
    (TensorGraphs.Object.assembleMap α.inv.underlying).onSort s
      ((TensorGraphs.Object.assembleMap α.hom.underlying).onSort s y) = y :=
  DFunLike.congr_fun (congrFun (congrArg TensorStructure.Hom.onSort
    ((TensorGraphs.Object.assembly R σ).mapIso ((Object.forget R σ).mapIso α)).hom_inv_id) s) y

/-- Membership in an original relation is preserved and reflected on the mark. -/
theorem domains_relation (r : σ.Rel) (x) :
    (A.rel r).member.value x ↔
      (B.rel r).member.value (Object.onInput α.hom.underlying (σ.relInputs r) x) := by
  refine ⟨α.hom.relation r x, fun h => ?_⟩
  have m := α.inv.relation r _ h
  rw [input_cancel] at m
  exact m

/-- Definedness of a partial operation is also reflected by the inverse map. -/
theorem domains_defined (p : σ.Partial) (x) :
    (A.op p).domain.member.value x ↔
      (B.op p).domain.member.value
        (Object.onInput α.hom.underlying (σ.partialArity p).inputs x) := by
  refine ⟨(α.hom.partialGraph p).sends x, fun h => ?_⟩
  have m := (α.inv.partialGraph p).sends _ h
  rw [input_cancel] at m
  exact m

/-- The two ambient points in a marked inclusion are tested simultaneously. -/
private theorem inclusion {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (D : DomainTables R M) (E : DomainTables R N)
    (f : M →ₗ[R] N) (g : N →ₗ[R] M) (inv : Function.LeftInverse g f)
    (h : ∀ x, D.member.value x ↔ E.member.value (f x)) (x y : M) :
    D.inclusion.value (x, y) ↔ E.inclusion.value (f x, f y) := by
  rw [D.agrees, E.agrees, h, inv.injective.eq_iff]

/-- No inclusion data are lost at a retained relation. -/
theorem domains_relation_inclusion (r : σ.Rel) (x y) :
    let f := Object.onInput α.hom.underlying (σ.relInputs r)
    (A.rel r).inclusion.value (x, y) ↔ (B.rel r).inclusion.value (f x, f y) :=
  inclusion (A.rel r) (B.rel r) _ _ (input_cancel α _) (domains_relation α r) x y

/-- The inclusion of the partial domain is tested even before a value is supplied. -/
theorem domains_partial_inclusion (p : σ.Partial) (x y) :
    let f := Object.onInput α.hom.underlying (σ.partialArity p).inputs
    (A.op p).domain.inclusion.value (x, y) ↔ (B.op p).domain.inclusion.value (f x, f y) :=
  inclusion (A.op p).domain (B.op p).domain _ _ (input_cancel α _) (domains_defined α p) x y

/-- The complete marked partial graph has exactly the same truth values in
the two coordinates, including false outputs and undefined points. -/
theorem domains_graph (p : σ.Partial) (x y) :
    (A.op p).graph.value (x, y) ↔ (B.op p).graph.value
      (Object.onInput α.hom.underlying (σ.partialArity p).inputs x,
        (TensorGraphs.Object.assembleMap α.hom.underlying).onSort (σ.partialArity p).output y) := by
  refine ⟨α.hom.partialGraph p x y, fun h => ?_⟩
  have g := α.inv.partialGraph p _ _ h
  rw [input_cancel, output_cancel] at g
  exact g

end Marks

end SHIGURE.Reconstruction.Relative.Modes
