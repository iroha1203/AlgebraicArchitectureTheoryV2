import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisComparisonGroupoid

/-! # Shared native comparisons of whole finite polynomial diagrams

Definition 8.5 uses one independent natural model isomorphism at each vertex.
That same isomorphism is used in every incident generator square, every fixed
block and every retained parameter. Its shared fixed-sort components are
identities independently of the optional fixed blocks. Thus the comparison is not a product of
independent edge comparisons. Full GL readout reuses the existing native
linear-isomorphism classification, including its independent inverse family.

## Implementation notes

The objects are CAN-0's original SemanticDiagram. Native vertex isomorphisms
are retained before matrix extraction, so their original primitive equations
and all-algebra meaning remain available. The original extra equations and
unit conditions are object conditions; arbitrary polynomials are not assumed
invariant under every basis change.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k}

/-- Definition 8.5's original whole-diagram comparison. Each vertex has one
native isomorphism, simultaneously constrained by all its occurrences. -/
structure WholeDiagramComparison (D E : SemanticDiagram P R) where
  vertexIso : (v : P.shape.Vertex) → NaturalLinearModelIso (D.models v) (E.models v)
  shared_source (e : P.shape.Edge) (s : (P.signature e.1).SortType)
      (hs : s ∈ P.sharedSorts e) (S : Type u) [CommRing S] [Algebra R S]
      (x : Fin (P.rank e.1 s) → S) : (vertexIso e.1).hom.app S s x = x
  shared_target (e : P.shape.Edge) (s : (P.signature e.1).SortType)
      (hs : s ∈ P.sharedSorts e) (S : Type u) [CommRing S] [Algebra R S]
      (x : Fin (P.rank e.2.1 ((P.interpretation e).onSort s)) → S) :
    (vertexIso e.2.1).hom.app S ((P.interpretation e).onSort s) x = x
  fixed (f : P.FixedBlock) (S : Type u) [CommRing S] [Algebra R S]
      (s : (P.fixedSignature f).SortType)
      (x : Fin (P.rank (P.fixedVertex f) ((P.fixedNames f).val.onSort s)) → S) :
    (vertexIso (P.fixedVertex f)).hom.app S ((P.fixedNames f).val.onSort s) x = x
  square (e : P.shape.Edge) (S : Type u) [CommRing S] [Algebra R S]
      (s : (P.signature e.1).SortType) (x : Fin (P.rank e.1 s) → S) :
    (E.edge e).val.app S s ((vertexIso e.1).hom.app S s x) =
      (vertexIso e.2.1).hom.app S ((P.interpretation e).onSort s)
        ((D.edge e).val.app S s x)
  parameter (p : P.Parameter) (S : Type u) [CommRing S] [Algebra R S] :
    (vertexIso (P.parameterVertex p)).hom.app S (P.parameterSort p)
      (fun j => algebraMap R S (D.parameters p j)) =
        (fun j => algebraMap R S (E.parameters p j))

namespace WholeDiagramComparison

variable {D E F : SemanticDiagram P R}

/-- Native vertex isomorphisms determine the complete comparison; the
remaining fields are precisely the original simultaneous conditions. -/
@[ext] theorem ext {a b : WholeDiagramComparison D E}
    (h : a.vertexIso = b.vertexIso) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- The literal native identity satisfies every original occurrence. -/
def refl (D : SemanticDiagram P R) : WholeDiagramComparison D D where
  vertexIso v := NaturalLinearModelIso.refl (D.models v)
  shared_source _ _ _ _ _ _ _ := rfl
  shared_target _ _ _ _ _ _ _ := rfl
  fixed _ _ _ _ _ _ := rfl
  square _ _ _ _ _ _ := rfl
  parameter _ _ _ _ := rfl

/-- Simultaneous composition uses the same intermediate vertex on every
incident generator and retains the original parameter vectors. -/
def trans (a : WholeDiagramComparison D E) (b : WholeDiagramComparison E F) :
    WholeDiagramComparison D F where
  vertexIso v := (a.vertexIso v).trans (b.vertexIso v)
  shared_source e s hs S _ _ x := by
    change (b.vertexIso _).hom.app S _ ((a.vertexIso _).hom.app S _ x) = x
    simp only [id_eq]
    rw [a.shared_source e s hs, b.shared_source e s hs]
  shared_target e s hs S _ _ x := by
    change (b.vertexIso _).hom.app S _ ((a.vertexIso _).hom.app S _ x) = x
    simp only [id_eq]
    rw [a.shared_target e s hs, b.shared_target e s hs]
  fixed f S _ _ s x := by
    change (b.vertexIso _).hom.app S _ ((a.vertexIso _).hom.app S _ x) = x
    simp only [id_eq]
    rw [a.fixed, b.fixed]
  square e S _ _ s x := by
    change (F.edge e).val.app S s
      ((b.vertexIso e.1).hom.app S s ((a.vertexIso e.1).hom.app S s x)) =
      (b.vertexIso e.2.1).hom.app S _
        ((a.vertexIso e.2.1).hom.app S _ ((D.edge e).val.app S s x))
    simp only [id_eq]
    rw [b.square, a.square]
  parameter p S _ _ := by
    change (b.vertexIso _).hom.app S _
      ((a.vertexIso _).hom.app S _ (fun j => algebraMap R S (D.parameters p j))) = _
    simp only [id_eq]
    rw [a.parameter, b.parameter]

/-- Reverse all simultaneous conditions using the original independent
inverse families; no invertibility of a state generator is required. -/
def symm (a : WholeDiagramComparison D E) : WholeDiagramComparison E D where
  vertexIso v := (a.vertexIso v).symm
  shared_source e s hs S _ _ x := by
    change (a.vertexIso e.1).inv.app S s x = x
    calc
      _ = (a.vertexIso e.1).inv.app S s ((a.vertexIso e.1).hom.app S s x) :=
        congrArg ((a.vertexIso e.1).inv.app S s) (a.shared_source e s hs S x).symm
      _ = x := (a.vertexIso e.1).toNaturalLinearStateIso.inv_hom_apply S s x
  shared_target e s hs S _ _ x := by
    change (a.vertexIso e.2.1).inv.app S ((P.interpretation e).onSort s) x = x
    calc
      _ = (a.vertexIso e.2.1).inv.app S _ ((a.vertexIso e.2.1).hom.app S _ x) :=
        congrArg ((a.vertexIso e.2.1).inv.app S _) (a.shared_target e s hs S x).symm
      _ = x := (a.vertexIso e.2.1).toNaturalLinearStateIso.inv_hom_apply S _ x
  fixed f S _ _ s x := by
    change (a.vertexIso _).inv.app S _ x = x
    calc
      _ = (a.vertexIso _).inv.app S _ ((a.vertexIso _).hom.app S _ x) :=
        congrArg ((a.vertexIso _).inv.app S _) (a.fixed f S s x).symm
      _ = x := (a.vertexIso _).toNaturalLinearStateIso.inv_hom_apply S _ x
  square e S _ _ s x := by
    have h := congrArg ((a.vertexIso e.2.1).inv.app S _)
      (a.square e S s ((a.vertexIso e.1).inv.app S s x))
    simp only [id_eq] at h
    rw [(a.vertexIso e.1).toNaturalLinearStateIso.hom_inv_apply,
      (a.vertexIso e.2.1).toNaturalLinearStateIso.inv_hom_apply] at h
    exact h.symm
  parameter p S _ _ := by
    have h := congrArg ((a.vertexIso (P.parameterVertex p)).inv.app S _)
      (a.parameter p S)
    simp only [id_eq] at h
    rw [(a.vertexIso _).toNaturalLinearStateIso.inv_hom_apply] at h
    exact h.symm

/-- Identity on the source retains every original native comparison. -/
theorem refl_trans (a : WholeDiagramComparison D E) : (refl D).trans a = a := by
  apply ext
  funext v
  apply NaturalLinearModelIso.ext <;> rfl

/-- Identity on the target retains every original native comparison. -/
theorem trans_refl (a : WholeDiagramComparison D E) : a.trans (refl E) = a := by
  apply ext
  funext v
  apply NaturalLinearModelIso.ext <;> rfl

/-- Whole comparison composition is the original associative function composition. -/
theorem trans_assoc {G : SemanticDiagram P R}
    (a : WholeDiagramComparison D E) (b : WholeDiagramComparison E F)
    (c : WholeDiagramComparison F G) : (a.trans b).trans c = a.trans (b.trans c) := by
  apply ext
  funext v
  apply NaturalLinearModelIso.ext <;> rfl

/-- The two original inverse families cancel at every vertex simultaneously. -/
theorem trans_symm (a : WholeDiagramComparison D E) : a.trans a.symm = refl D := by
  apply ext
  funext v
  apply NaturalLinearModelIso.ext
  · exact (a.vertexIso v).toNaturalLinearStateIso.hom_inv_id
  · exact (a.vertexIso v).toNaturalLinearStateIso.hom_inv_id

/-- Reverse cancellation retains the complete target diagram. -/
theorem symm_trans (a : WholeDiagramComparison D E) : a.symm.trans a = refl E := by
  apply ext
  funext v
  apply NaturalLinearModelIso.ext
  · exact (a.vertexIso v).toNaturalLinearStateIso.inv_hom_id
  · exact (a.vertexIso v).toNaturalLinearStateIso.inv_hom_id

/-- Extract one full GL family per vertex from the independent native
comparison, reusing the existing all-algebra linear classification. -/
def matrices (a : WholeDiagramComparison D E) : P.ComparisonMatrices R :=
  fun v => (a.vertexIso v).toNaturalLinearStateIso.toBasisFamily

/-- The full extracted matrix recovers the independent forward family. -/
theorem matrices_natural (a : WholeDiagramComparison D E) (v : P.shape.Vertex) :
    (a.matrices v).natural = (a.vertexIso v).hom :=
  (a.vertexIso v).toNaturalLinearStateIso.toBasisFamily_natural

/-- The same extracted GL recovers the independent inverse family. -/
theorem matrices_inverse_natural (a : WholeDiagramComparison D E) (v : P.shape.Vertex) :
    (a.matrices v)⁻¹.natural = (a.vertexIso v).inv :=
  (a.vertexIso v).toNaturalLinearStateIso.toBasisFamily_inv_natural

/-- No independent native whole comparison is lost by the GL readout. -/
theorem matrices_injective :
    Function.Injective (matrices (D := D) (E := E)) := by
  intro a b h
  apply ext
  funext v
  apply NaturalLinearModelIso.ext
  · exact (a.matrices_natural v).symm.trans
      ((congrArg PolynomialBasisFamily.natural (congrFun h v)).trans (b.matrices_natural v))
  · exact (a.matrices_inverse_natural v).symm.trans
      ((congrArg (fun G : PolynomialBasisFamily R (P.rank v) => G⁻¹.natural)
        (congrFun h v)).trans (b.matrices_inverse_natural v))

end WholeDiagramComparison

/-- The original semantic objects and their simultaneous native comparisons
form the finite-presentation comparison groupoid of Definition 8.5. -/
instance semanticDiagramGroupoid : Groupoid (SemanticDiagram P R) where
  Hom := WholeDiagramComparison
  id := WholeDiagramComparison.refl
  comp := WholeDiagramComparison.trans
  id_comp := WholeDiagramComparison.refl_trans
  comp_id := WholeDiagramComparison.trans_refl
  assoc := WholeDiagramComparison.trans_assoc
  inv := WholeDiagramComparison.symm
  inv_comp := WholeDiagramComparison.symm_trans
  comp_inv := WholeDiagramComparison.trans_symm

end SHIGURE.ConstrainedChanges
