import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisTests
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisEdge
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisBundles

/-! # Detecting polynomial declaration descent on coefficient covers in Theorem 10.6

## Implementation notes

Use the original bundles on each common sort. The comparison to
quasi-coherent descent detects equations of linear maps without
recovering a declaration transition in advance. This allows a test
before imposing the two equations on the raw data.
-/

noncomputable section
namespace SHIGURE.PolySupport
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl PolyBridge
universe u v w t a b' c d
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)

/-- Changing coefficients preserves the declaration equations of Definition 10.4. -/
theorem valid_baseChange (f : T ⟶ S) (A : (wholeContext r b S).Raw K)
    (h : (wholeContext r b S).valid K A) :
    (wholeContext r b T).valid K ((baseChange r b K f).move A) := by
  rw [valid_iff_edges] at h ⊢
  constructor
  · intro i s hi
    rw [edge_baseChange, h.1 i s hi, CategoryTheory.Functor.map_id]
    rfl
  · intro i j k s hi hj hk
    rw [edge_baseChange, edge_baseChange, edge_baseChange, ← Functor.map_comp,
      h.2 i j k s hi hj hk]

/-- For the total polynomial fragment of Theorem 10.6, a family detecting
quasi-coherent maps detects the declaration unit and cocycle. -/
theorem valid_iff_family {ι : Type t} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    [(CoeffPairs.Nerve.compare quasiCoherentModulesPseudofunctor f).Faithful]
    (A : (wholeContext r b S).Raw K) :
    (wholeContext r b S).valid K A ↔
      ∀ a, (wholeContext r b (X a)).valid K ((baseChange r b K (f a)).move A) := by
  refine ⟨fun h a => valid_baseChange r b K (f a) A h, fun h => ?_⟩
  have tests := fun a => (valid_iff_edges r b K _).mp (h a)
  apply (valid_iff_edges r b K A).mpr
  constructor
  · intro i s hi
    have p := ((A.obj i).carrierRank ⟨s,hi⟩).1
    apply bundle_ext f p p
    intro a
    rw [CategoryTheory.Functor.map_id, ← edge_baseChange]
    exact (tests a).1 i s hi
  · intro i j k s hi hj hk
    apply bundle_ext f ((A.obj k).carrierRank ⟨s,hk⟩).1 ((A.obj i).carrierRank ⟨s,hi⟩).1
    intro a
    rw [Functor.map_comp, ← edge_baseChange, ← edge_baseChange, ← edge_baseChange]
    exact (tests a).2 i j k s hi hj hk

/-- The fppf case of the declaration test in Theorem 10.6. -/
theorem valid_iff_fppf (C : FppfCover.{u,t} S) (A : (wholeContext r b S).Raw K) :
    (wholeContext r b S).valid K A ↔
      ∀ a, (wholeContext r b (C.X a)).valid K ((baseChange r b K (C.f a)).move A) := by
  letI := CoeffPairs.Nerve.fppf C
  exact valid_iff_family r b K C.f A

/-- The Zariski case with the original open family of Theorem 10.6. -/
theorem valid_iff_openCover (C : Scheme.OpenCover.{t} S) (A : (wholeContext r b S).Raw K) :
    (wholeContext r b S).valid K A ↔
      ∀ a, (wholeContext r b (C.X a)).valid K ((baseChange r b K (C.f a)).move A) := by
  letI := CoeffPairs.Nerve.zariski C
  exact valid_iff_family r b K C.f A

end SHIGURE.PolySupport
