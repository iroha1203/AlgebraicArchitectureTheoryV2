import Formal.SHIGURE.Part4.Ariadne.ReassembleEquivalence
import Formal.SHIGURE.Part4.Ariadne.AssemblyCharts

/-! # The representation of a union of members in Theorem 11.7

## Implementation notes

Compute external occurrences relative to the original family. Merely
intersecting the union with its own children would incorrectly retain
every always-permitted edge as public. Child charts still account for
all external occurrences, even outside the parent's region.
-/

noncomputable section
namespace SHIGURE.Ariadne.Reassemble
open Assembly CategoryTheory Quiver Partition
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {J : Type l}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)] [∀ x, FiniteDimensional k (R.A x)]
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (L : Layout K) (H : Frame K R) (e : L.P.Fixed H) (fin : K.IsFinite)
  (U : J → Closed K) (A : Set J)

/-- The intermediate blocks and section of Step 4, independent of all scopes. -/
def regionChart : Chart k L H :=
  generate k lin L H e fin (region U A) (external U A)

/-- Original charts for the indices being assembled, including edges
shared with members outside the current union. -/
def parts (i : A) : Chart k L H := members k lin L H e fin U i.val

/-- Every other child is external to the individual member. -/
theorem parts_external (i j : A) (h : j ≠ i) :
    (parts k lin L H e fin U A j).U.edges ⊆ (parts k lin L H e fin U A i).O :=
  members_external k lin L H e fin U (i := i.val) (j := j.val)
    (fun eq => h (Subtype.ext eq))

/-- For any subset, including an empty one, a single generation gives
mutually inverse functors for every allowed set. -/
theorem generated :
    let C := parts k lin L H e fin U A
    let D := regionChart k lin L H e fin U A
    let out := parts_external k lin L H e fin U A
    ∀ S : Set L.Candidate, (assemble C out D rfl S ⋙ separate C out D rfl S = 𝟭 _) ∧
      (separate C out D rfl S ⋙ assemble C out D rfl S = 𝟭 _) := by
  intro C D out S
  exact ⟨assemble_separate C out D rfl S, separate_assemble C out D rfl S⟩

end SHIGURE.Ariadne.Reassemble
