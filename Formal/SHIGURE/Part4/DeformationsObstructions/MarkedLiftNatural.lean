import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftFiber

/-!
# Naturality of marked lifts (Setting 12.1 and Theorem 12.2)

Implementation notes. A morphism of reductions is a `k`-algebra map
`f` over `R`, so it preserves the specified coefficients from `k`.
We restrict the original semantic coefficient functor to the fiber.
Defining transport by conjugation through `lifts` would leave its
agreement with the given action on models and edges to be proved.
-/

noncomputable section
namespace SHIGURE.MarkedLift
open CategoryTheory SemanticChanges.CompletionCandidates
open ConstrainedChanges ConstrainedChanges.FinitePolynomialCandidateBaseChange

universe u
variable {k R B C : Type u} [CommRing k] [CommRing R] [CommRing B] [CommRing C]
  [Algebra k R] [Algebra k B] [Algebra k C]
  (P : PolynomialDiagramSpec k) (D : SemanticDiagram P R)
  (π : B →ₐ[k] R) (π' : C →ₐ[k] R) (f : B →ₐ[k] C)

/-- Postcomposition over the reduction ring acts on the point fiber of Setting 12.1. -/
def mapPoints (w : π'.comp f = π) (g : Points P D π) : Points P D π' :=
  ⟨f.comp g.val, by
    rw [← AlgHom.comp_assoc, w]
    exact g.property⟩

/-- The chart of Theorem 8.6 gives strict composition on semantic objects,
which permits restriction to the equality fiber in `mapSolutions`. -/
theorem coefficient_obj_comp (E : SemanticDiagram P B) :
    (semanticDiagramCoefficientFunctor (P := P) π').obj
        ((semanticDiagramCoefficientFunctor (P := P) f).obj E) =
      (semanticDiagramCoefficientFunctor (P := P) (π'.comp f)).obj E := by
  obtain ⟨g, rfl⟩ := (P.ringPointSemanticEquiv (R := B)).surjective E
  rw [ringPointSemanticEquiv_natural P f g, ringPointSemanticEquiv_natural P π',
    ringPointSemanticEquiv_natural P (π'.comp f), AlgHom.comp_assoc]

/-- Change coefficients of a marked diagram while retaining the prescribed
reduction of Setting 12.1, including its identifications. -/
def mapSolutions (w : π'.comp f = π) (E : Solutions P D π) : Solutions P D π' :=
  ⟨(semanticDiagramCoefficientFunctor (P := P) f).obj E.val, by
    rw [coefficient_obj_comp, w]
    exact E.property⟩

/-- Theorem 12.2. Evaluating a lifted point commutes with every morphism
of reductions over the fixed base. -/
theorem lifts_natural (w : π'.comp f = π) (g : Points P D π) :
    mapSolutions P D π π' f w (lifts P D π g) =
      lifts P D π' (mapPoints P D π π' f w g) :=
  Subtype.ext (ringPointSemanticEquiv_natural P f g.val)

/-- The inverse direction of Theorem 12.2 transports every extracted
coordinate, including the inverses introduced for unit conditions. -/
theorem lifts_symm_natural (w : π'.comp f = π) (E : Solutions P D π) :
    (lifts P D π').symm (mapSolutions P D π π' f w E) =
      mapPoints P D π π' f w ((lifts P D π).symm E) := by
  apply (lifts P D π').injective
  rw [Equiv.apply_symm_apply, ← lifts_natural, Equiv.apply_symm_apply]

end SHIGURE.MarkedLift
