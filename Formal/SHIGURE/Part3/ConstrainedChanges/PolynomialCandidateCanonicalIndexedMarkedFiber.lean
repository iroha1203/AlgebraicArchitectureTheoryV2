import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalIndexedPins

/-! # Fixed-index original marked Hom on its actual common shape

## Implementation notes

Each chart object carries its own cover in `FppfCover.{u,u}` over the same base.
The shape identification aligns their original Execution actions. The two sides
of the equivalence impose the same named module-map equations, expressed in the
original descended diagrams and in the common indexed diagram, respectively.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory SchemeDescent
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
    (T : Over (Spec (.of k)))

/-- An original chart object retains its original translation index and its
own `FppfCover.{u,u}` with its matrix descent record over the common base. -/
abbrev IndexedChartObject :=
  Σ i, Σ C : FppfCover.{u,u} T.left, RawPairwiseGL (P i) T C

/-- Realize the indexed diagrams of Definition 8.5 on a common shape while retaining each object's
fppf cover and gluing data. -/
private abbrev actualDiagrams :
    Diagrams (X := T.left) (P := P) (same := same)
      (fun i => Σ C : FppfCover.{u,u} T.left, RawPairwiseGL (P i) T C) :=
  ofPairedCharts (P := P) (same := same) T

variable (D E : IndexedChartObject (P := P) T) (φ : D.1 ⟶ E.1)

local notation "shape" => Eq.trans (same (Sigma.fst D)) (Eq.symm (same (Sigma.fst E)))
local notation "α" => originalIndexVertexTheoryIso J.theory φ
local notation "a" => originalIndexVertexInterpretation J.theory φ
local notation "ha" => originalIndexVertexInterpretation_arrow J.theory φ

/-- Index each source mark by its original vertex, its arity, and its declared name. -/
abbrev canonicalMarkedNames :=
  Σ z : (P D.1).shape.Vertex, Σ n : ℕ,
    (((originalNamedPins J T).names n (vertexOfEq (same D.1) z)).obj D.1)

/-- Read the source mark and its translated target mark as a matched pair of native module maps. -/
def canonicalPins (name : canonicalMarkedNames J T D) :
    RefinedPinPair D.2.2 E.2.2 shape a :=
  canonicalIndexedPinPair J φ D.2.2 E.2.2 name.1 name.2.1 name.2.2

/-- Fix the translation arrow of Definition 8.5 before imposing the named equations on comparisons
of the descended charts. -/
private abbrev NativeIndexFiber :=
  {W : Comparison (actualDiagrams (same := same) T) J.theory D E // W.index = φ}

/-- Use the given shape identifications to encode a whole comparison over a fixed arrow as an
indexed comparison in Theorem 8.6. -/
private def nativeFiberEquiv :
    OriginalWholeAtIndex J.theory φ D.2.2 E.2.2 ≃ NativeIndexFiber J T D E φ :=
  (originalIndexedWholeFiberEquiv J.theory φ D.2.2 E.2.2).trans
    (show CommonWholeAtIndex J.theory φ D.2.2 E.2.2 ≃ NativeIndexFiber J T D E φ from
      { toFun := fun W => ⟨⟨φ, W.val, W.property⟩, rfl⟩
        invFun := fun W => ⟨W.val.whole, fun v => by
          simpa only [W.property] using W.val.vertex_base v⟩
        left_inv := fun W => Subtype.ext rfl
        right_inv := fun W => Subtype.ext (Comparison.ext W.property.symm rfl) })

/-- Transport the named equations along the common shape to restrict the whole comparison
equivalence of Theorem 8.6 to marked arrows. -/
private theorem originalPins_iff_native (W) :
    (∀ p, originalPinEquation D.2.2 E.2.2 shape a α ha (canonicalPins J T D E φ p) W) ↔
      PreservesNamedPins (actualDiagrams (same := same) T) J.theory (originalNamedPins J T)
        ((nativeFiberEquiv J T D E φ) W).val := by
  constructor
  · intro h n v p
    obtain ⟨z, rfl⟩ := vertexOfEq_surjective (same D.1) v
    exact (canonicalIndexedPinPair_iff J φ D.2.2 E.2.2 z n p W).2 (h ⟨z, n, p⟩)
  · intro h p
    exact (canonicalIndexedPinPair_iff J φ D.2.2 E.2.2 p.1 p.2.1 p.2.2 W).1
      (h p.2.1 (vertexOfEq (same D.1) p.1) p.2.2)

/-- The original whole comparison equipped with preservation of every named native pin. -/
abbrev NativeMarkedHom :=
  {W : Comparison (actualDiagrams (same := same) T) J.theory D E //
    PreservesNamedPins (actualDiagrams (same := same) T) J.theory (originalNamedPins J T) W}

/-- Impose preservation of the names of Definition 8.5 on the comparison fiber over the chosen
translation arrow. -/
private abbrev MarkedNativeIndexFiber :=
  {W : NativeIndexFiber J T D E φ //
    PreservesNamedPins (actualDiagrams (same := same) T) J.theory (originalNamedPins J T) W.val}

/-- Exchange the pin and index restrictions on the same comparison to assemble the marked Hom
equivalence of Theorem 8.6. -/
private def reassociateMarkedFiber :
    MarkedNativeIndexFiber J T D E φ ≃ {W : NativeMarkedHom J T D E // W.val.index = φ} where
  toFun W := ⟨⟨W.val.val, W.property⟩, W.val.property⟩
  invFun W := ⟨⟨W.val.val, W.property⟩, W.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- At the original index arrow the candidate's simultaneous original
pin equations are precisely preservation of the actual native marks. -/
def canonicalIndexedMarkedNativeFiberEquiv :=
  (Equiv.subtypeEquiv (nativeFiberEquiv J T D E φ) (originalPins_iff_native J T D E φ)).trans
    (reassociateMarkedFiber J T D E φ)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
