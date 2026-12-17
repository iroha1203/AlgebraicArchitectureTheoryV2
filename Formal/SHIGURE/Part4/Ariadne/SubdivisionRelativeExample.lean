import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeEdges
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorIdentity
import Formal.SHIGURE.Part4.Ariadne.ReferenceExample

/-! # One forbidden candidate beside a subdivided loop in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace ScopeTest
open CellExample ReferenceExample

/-- Fix the original vertex, leave both loops outside the fixed
part and distinguish only the first as a candidate. -/
def data : Layout cells where
  P := { vertices := Set.univ
         edges := ∅
         faces := ∅
         triples := ∅
         edge := fun _ h => False.elim h
         face := fun _ h => False.elim h
         triple := fun _ h => False.elim h }
  candidates := {loop false}
  outside _ _ h := False.elim h

/-- The loop to be subdivided is not the marked candidate. -/
theorem allowed : loop true ∈ data.always :=
  ⟨fun h => h, fun h => Bool.false_ne_true (congrArg
    (fun b : Edge (Quiver.SingleObj Bool) => b.2.2) (Eq.symm h))⟩

variable {G : Type w} [CommGroup G]

/-- A nonidentity correction on the remaining loop tests the
permission. The free first segment cannot rescue a forbidden label. -/
theorem check (g : G) (hg : g ≠ 1) (S : Set data.Candidate) :
    let F := unitFactor (ReferenceExample.frame (1 : G)) (loop true)
    ∀ a : F.Mid, F.expand (fun b => coordinate b.2.1 g) a ∈
      (layout (loop true) data).C1 F.selection (scope (loop true) data allowed S) ↔
      (⟨loop false, rfl⟩ : data.Candidate) ∈ S := by
  intro F a
  rw [F.scoped_edges, F.collapse_expand, Layout.mem_C1]
  constructor
  · intro h
    by_contra he
    exact hg (congrArg ((ReferenceExample.selection G).act (x := vertex))
      (h.2 ⟨loop false, rfl⟩ he))
  · intro hs
    constructor
    · funext b
      exact False.elim b.property
    · intro b hb
      exact False.elim (hb ((show (⟨loop false,rfl⟩ : data.Candidate) = b from
        Subtype.ext (Eq.symm b.property)) ▸ hs))

end ScopeTest

end SHIGURE.Ariadne.Subdivision
