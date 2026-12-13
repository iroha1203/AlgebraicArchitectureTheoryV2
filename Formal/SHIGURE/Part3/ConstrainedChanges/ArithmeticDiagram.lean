import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramResidualChart
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticIdeal

/-! # Finite equations for vertex Laws in Definition 8.5

The original `P.equation` uses primitive terms. Its syntax cannot express
zero, addition or scalar multiplication directly on the carrier. Compiling
a Law to coefficient equations in `extraEquation` preserves the original
signature, translations and fixed data. The independent semantic test is
equivalent to these equations by `holds_iff` and `compile_iff`. The names
remain in `DiagramLaws`, even when several Laws give the same coefficient.

Use the original common ambient ring, before any equations or unit
conditions are imposed. Specializing its generic operations gives exactly
the independently supplied operations, so every additional equation can
be read on every test algebra without a degree assumption on the Law.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges

open PolynomialRealizations SemanticChanges.CompletionCandidates MvPolynomial

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- A finite family of Definition 6.1 Laws in each original vertex signature. -/
structure DiagramLaws (P : PolynomialDiagramSpec k) where
  Name : P.shape.Vertex → Type u
  finite (v : P.shape.Vertex) : Finite (Name v)
  law (v : P.shape.Vertex) : Name v → ArithmeticEquation k (P.signature v)

attribute [instance] DiagramLaws.finite

namespace DiagramLaws

variable {P : PolynomialDiagramSpec k} (L : DiagramLaws P)

/-- The semantic test uses the original model at each vertex, without extracting coordinates. -/
def Holds (D : SemanticDiagram P R) : Prop :=
  ∀ v i, (D.models v).val.satisfiesLaw (algebraMap k R) (L.law v i).2.2

/-- The candidate test is the complete set of output and monomial equations. -/
def Coefficients (x : P.RawData R) : Prop :=
  ∀ v i j m, coeff m ((x.vertex v).arithmeticResidual (algebraMap k R) (L.law v i).2.2 j) = 0

/-- The actual finite support at one vertex in the unrestricted chart. -/
def generators (v : P.shape.Vertex) : Finset P.Ambient :=
  (P.universalRaw.vertex v).arithmeticGenerators (L.law v)

/-- Append the new equations to the old list, retaining the entire coordinate
type, all translation data, all fixed blocks and all named unit conditions. -/
def compile : PolynomialDiagramSpec k :=
  { P with
    EquationName := P.EquationName ⊕ (Σ v, ↥(L.generators v))
    equationFinite := by infer_instance
    extraEquation := Sum.elim P.extraEquation (fun p => p.2.val) }

/-- Arbitrary specialization detects the actual model Law at the vertex. -/
theorem generators_iff (x : P.RawData R) (v : P.shape.Vertex) :
    (∀ g ∈ L.generators v, aeval x.coordinates g = 0) ↔
      ∀ i, (x.vertex v).satisfiesLaw (algebraMap k R) (L.law v i).2.2 := by
  have h := (P.universalRaw.vertex v).arithmeticIdeal_le_ker_iff (L.law v)
    (aeval x.coordinates)
  rw [P.universal_vertex_specialize x v] at h
  refine Iff.trans ?_ h
  exact (Ideal.span_le (s := (L.generators v : Set P.Ambient))
    (I := RingHom.ker (aeval x.coordinates).toRingHom)).symm

/-- No coefficient can disappear from the candidate test by truncation. -/
theorem coefficients_iff (x : P.RawData R) :
    L.Coefficients x ↔ ∀ v, ∀ g ∈ L.generators v, aeval x.coordinates g = 0 := by
  refine forall_congr' fun v => Iff.trans ?_ (L.generators_iff x v).symm
  exact forall_congr' fun i =>
    ((x.vertex v).satisfiesLaw_iff_coeff_zero _ (L.law v i).2.2).symm

/-- The added finite equations and the original extra locus are tested independently. -/
theorem compile_iff (x : P.RawData R) :
    (∀ a, aeval x.coordinates (L.compile.extraEquation a) = 0) ↔
      (∀ a, aeval x.coordinates (P.extraEquation a) = 0) ∧ L.Coefficients x := by
  rw [L.coefficients_iff]
  constructor
  · intro h
    exact ⟨fun a => h (.inl a), fun v g hg => h (.inr ⟨v, g, hg⟩)⟩
  · rintro ⟨h, hg⟩ (a | ⟨v, g, mem⟩)
    · exact h a
    · exact hg v g mem

/-- The original independent meaning is detected by this very same coefficient test. -/
theorem holds_iff (D : SemanticDiagram P R) :
    L.Holds D ↔ L.Coefficients D.toNaturalDiagramData.readout := by
  rw [L.coefficients_iff]
  refine forall_congr' fun v => Iff.trans ?_ (L.generators_iff _ v).symm
  have e : D.toNaturalDiagramData.readout.vertex v = (D.models v).val :=
    D.toNaturalDiagramData.readout_recovers_vertex v
  rw [e]

end DiagramLaws
end SHIGURE.ConstrainedChanges
