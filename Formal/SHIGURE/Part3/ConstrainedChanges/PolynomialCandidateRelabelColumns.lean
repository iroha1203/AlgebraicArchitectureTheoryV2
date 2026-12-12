import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeFrameAction
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinPullback

/-! # Relabelling frames along the common shape

## Implementation notes

Identify the test objects only by the given vertex equalities.
This keeps the sort and every column, including zero-rank frames.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges RealizationFamilies.Quotient

variable {X : Scheme.{u}} {n : ℕ} {A B A₀ B₀ : TotalCategory (sheafPolynomialDiagramSemantics X)}


variable {Y : Scheme.{u}} (q : Y ⟶ X)

local notation "L" => Marked.freeModuleSheaf Y n
local notation "F" => nativePolynomialPullback q

/-- Read a frame of Theorem 8.6 under the vertex identification
in the common execution of Definition 8.5. -/
def relabelColumns (e : A = A₀) (p : Points L ((F).obj A₀)) : Points L ((F).obj A) :=
  e.symm ▸ p

/-- The columns of a frame still give an isomorphism after
relabelling the vertex for Theorem 8.6. -/
theorem relabelColumns_isIso (e : A = A₀) (p : Points L ((F).obj A₀)) (hp : IsIso p.2) :
    IsIso (relabelColumns q e p).2 := by
  cases e
  exact hp

/-- The GL action of Theorem 8.6 is unchanged by reindexing
the original isomorphism along the two vertex identifications. -/
theorem relabelColumns_action (e : A = A₀) (d : B = B₀)
    (f : A ≅ B) (g : A₀ ≅ B₀) (h : HEq f g)
    (p : Points L ((F).obj A₀)) (t : Points L ((F).obj B₀))
    (G : Matrix.GeneralLinearGroup (Fin n) Γ(Y, ⊤))
    (act : map L ((F).map g.hom) p = frameAction t G) :
    map L ((F).map f.hom) (relabelColumns q e p) = frameAction (relabelColumns q d t) G := by
  cases e
  cases d
  cases h
  exact act

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
