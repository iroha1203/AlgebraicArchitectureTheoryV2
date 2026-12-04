import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeQuantityRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeSubsignature

/-! # All native typing and raw Law equations in the ambient candidate presentation

## Implementation notes

The typing profile is global, so the operation and quantity indices of a
raw Law remain the original ones throughout compilation. Each Law also
retains its declaration vertex. The enclosing vertex declarations check
support of the raw syntax there, before using its normal form in the local
Part I theory. A normalized equation can forget names that still occur in
the written Law.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.NativeTyping
open CategoryTheory DeclaredQuantity PolynomialDiagramSchema
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]
variable {kind : Fin D.primitiveCount → Bool} {vertexCount : ℕ}

/-- One original typing for all declarations, and Law syntax on the native
part of that signature. The full list of typing tests is derived from the types. -/
structure Source (D : DiagramSignature) (k : Type u) [CommRing k] (kind : Fin D.primitiveCount → Bool)
    (vertexCount : ℕ) where
  profile : Profile D kind
  lawCount : ℕ
  /-- The vertex that originally declares each raw Law. -/
  lawVertex : Fin lawCount → Fin vertexCount
  law : Fin lawCount → NativeLaw profile.signature k profile.quantityKind

namespace Source
variable (S : Source D k kind vertexCount)

/-- The native subsystem with no marked primitives and no original Law declarations. -/
def empty (D : DiagramSignature) (k : Type u) [CommRing k] (kind : Fin D.primitiveCount → Bool)
    (vertexCount : ℕ) : Source D k kind vertexCount :=
  ⟨fun _ => .polynomial, 0, Fin.elim0, Fin.elim0⟩

/-- Typing rows are indexed by native operations and output coordinates.
A Law row retains the index of its original raw declaration. -/
abbrev RowIndex :=
  (Σ f : Fin S.profile.signature.primitiveCount, Fin (S.profile.signature.rank (S.profile.signature.output f))) ⊕ Fin S.lawCount

/-- Include either a multilinearity test or the normal form of the selected
raw Law in the ambient coordinate presentation, using the original names. -/
def equation : S.RowIndex → ScalarEquation D k
  | .inl ⟨f,j⟩ => S.profile.includeEquation (row f j)
  | .inr i => S.profile.includeEquation (S.law i).declared.compile.equation

/-- Intrinsic typing and evaluation of the original unnormalized Part II
syntax on the same candidate's reconstructed native maps, at all local inputs. -/
def Holds (c : k →+* R) (A : SemanticData D R) : Prop :=
  letI := c.toAlgebra
  (∀ f, Multilinear (S.profile.restrict A) f) ∧
    ∀ i, RawHolds (S.profile.restrict A) S.profile.quantity_fixed (S.law i)

/-- The generated rows enforce both intrinsic multilinearity and the original
unnormalized Laws, evaluated on the reconstructed native maps. -/
theorem equations_iff (c : k →+* R) (A : SemanticData D R) :
    (∀ z, (S.equation z).Holds c A) ↔ S.Holds c A := by
  letI := c.toAlgebra
  let B := S.profile.restrict A
  constructor
  · intro h
    have typed f := (rows_iff B c f).mp (fun j => (S.profile.includeEquation_iff _ c A).mp (h (.inl ⟨f,j⟩)))
    refine ⟨typed,fun i => ?_⟩
    apply (raw_iff B S.profile.quantity_fixed typed (S.law i)).mp
    exact ((S.law i).declared.compile.equation_holds_iff c B).mp ((S.profile.includeEquation_iff _ c A).mp (h (.inr i)))
  · rintro ⟨typed,laws⟩ (⟨f,j⟩ | i)
    · exact (S.profile.includeEquation_iff _ c A).mpr ((rows_iff B c f).mpr (typed f) j)
    · apply (S.profile.includeEquation_iff _ c A).mpr
      exact ((S.law i).declared.compile.equation_holds_iff c B).mpr
        ((raw_iff B S.profile.quantity_fixed typed (S.law i)).mpr (laws i))

/-- An ambient comparison preserves the multilinearity conditions and each
original raw native Law, via the same comparison on its normalized equation. -/
theorem holds_of_comparison (c : k →+* R) {A B : SemanticObject (rawPresentation D k) c} (g : A ⟶ B)
    (h : S.Holds c A.val) : S.Holds c B.val := by
  letI := c.toAlgebra
  let a := S.profile.restrictRaw c A
  let b := S.profile.restrictRaw c B
  let φ : a ⟶ b := S.profile.restrictComparison g
  have typed f := multilinear_of_comparison (S.profile.restrictComparison g) (h.1 f)
  refine ⟨typed,fun i => ?_⟩
  apply (raw_iff b.val S.profile.quantity_fixed typed (S.law i)).mp
  exact (S.law i).declared.compile.holds_of_comparison φ
    ((raw_iff a.val S.profile.quantity_fixed h.1 (S.law i)).mpr (h.2 i))

/-- The empty native source imposes no multilinearity conditions on named primitives and no native
Law equations. -/
theorem empty_holds (c : k →+* R) (A : SemanticData D R) : (empty D k kind vertexCount).Holds c A := by
  refine ⟨fun f => ?_,fun i => i.elim0⟩
  let n := (Finite.equivFin (empty D k kind vertexCount).profile.Named).symm f
  have h := n.property
  change false = true at h
  contradiction

/-- The actual native model reconstructs the candidate exactly on every typed
primitive, and it retains the original shared carrier labels. -/
theorem recovers (c : k →+* R) (A : SemanticData D R)
    (typed : letI := c.toAlgebra; ∀ f, Multilinear (S.profile.restrict A) f) :
    letI := c.toAlgebra
    (reconstructed (k := k) (S.profile.restrict A) S.profile.quantity_fixed).realize (S.profile.restrict A) =
      S.profile.restrict A := by
  letI := c.toAlgebra
  exact realize_eq _ _ typed

end Source
end SHIGURE.ConstrainedChanges.PolynomialCandidates.NativeTyping
