import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafVertex

/-! # Fixed identifications on supported sheaf vertices

## Implementation notes

Factor the original fixed names through the context of Construction 7.5.
Equality of the two reducts on each test transports the entire fixed map.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))

attribute [local instance] FixedShared.emptyTheoryRelIsEmpty FixedShared.emptyTheoryPartialIsEmpty

variable {X : Scheme.{u}} {v : P.shape.Vertex}
    {A : SheafPolynomialModel X (P.theory v) (P.rank v) (P.degree v).toSheaf}
    {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
    (n : SignatureNames K (P.signature v))
    (s : ∀ i, Declaration.sort (n.onSort i) ∈ (U v).declarations)
    (t : ∀ i, Declaration.total (n.onTotal i) ∈ (U v).declarations)
    (q : ∀ i, Declaration.quantity (n.onQuantity i) ∈ (U v).declarations)

local notation "incl" => n.toInterpretation (T := P.theory v)
local notation "subincl" => SignatureNames.toInterpretation (retainedFixedNames (U v) n s t q)
    (T := equationTheory (selectedEquation (U v)))

omit [IsEmpty K.Rel] [IsEmpty K.Partial] in
/-- Theorem 8.6, step 5. The two interpretations of a fixed name
evaluate to the same model. The fixed sort, operation and quantity
declarations in the context suffice for the factorization. -/
theorem selectedSheafFixedTest (B : SheafPolynomialModel X (P.theory v)
    (P.rank v) (P.degree v).toSheaf) (Y : Scheme.{u}) (g : Y ⟶ X) :
    (incl).pullback.obj (B.toModel Y g) =
      (subincl).pullback.obj ((selectedSheafVertex P U B).toModel Y g) := by
  apply ObjectProperty.FullSubcategory.ext
  refine (n.toInterpretation_pullback_obj_restrict (B.toModel Y g)).trans (Eq.trans ?_
    ((retainedFixedNames (U v) n s t q).toInterpretation_pullback_obj_restrict
      ((selectedSheafVertex P U B).toModel Y g)).symm)
  have read : ((selectedSheafVertex P U B).toModel Y g).obj =
      (Selected.names (U v)).restrict (B.toModel Y g).obj :=
    namedTest (S := P.theory v) (Selected.names (U v))
      (LocallyFreePolynomialModels.ofBounded B) Y g
  rw [read, ← SignatureNames.restrict_comp, retainedFixedNames_comp]

/-- Theorem 8.6, step 5. Retain the original whole fixed isomorphism
of Definition 8.5, separately for each name even on coincident sorts. -/
def selectedSheafFixed {m : K.SortType → ℕ} {d : SheafPolynomialDegreeBounds K}
    {F : SheafPolynomialModel X K.emptyTheory m d}
    (h : SheafPolynomialEndpointIso incl F A) :
    SheafPolynomialEndpointIso subincl F (selectedSheafVertex P U A) where
  onSort := h.onSort
  preserves Y g := by
    let f := (h.preserves Y g).toModelHom ≫ eqToHom (selectedSheafFixedTest P U n s t q A Y g)
    apply (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
    refine ⟨f, ?_⟩
    intro i x
    simp only [f, Model.comp_apply, Model.eqToHom_apply, PrimitivePreserves.toModelHom_apply]
    rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
