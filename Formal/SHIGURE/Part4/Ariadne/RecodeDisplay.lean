import Formal.SHIGURE.Part4.Ariadne.RecodeKernel
import Formal.SHIGURE.Part4.Ariadne.RecodeReindex

/-! # Displaying the full strict composition in the original vertex bases

## Implementation notes

On each edge keep the two entries of (11.9) in the target vertex basis,
including public candidates. Use the range of the injective coordinate
map as the set of admissible arrays. Thus no new assumption about which
arrays occur is made, even for empty relations or empty private supports.
-/

noncomputable section
namespace SHIGURE.Ariadne.Recode
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Module
variable {I I' I'' : V → Type*}
  (b : ∀ x, Basis (I x) k (R.A x)) (b' : ∀ x, Basis (I' x) k (R.A x))
  (b'' : ∀ x, Basis (I'' x) k (R.A x))
variable (C : J → Chart k L H) (S : Set L.Candidate)

/-- Both the public correction and the internal kernel vector in input coordinates. -/
def entries (a : Glue C S) (i : J) (d : (C i).U.edges) :
    (I d.val.2.1 →₀ k) × (I d.val.2.1 →₀ k) :=
  ((b d.val.2.1).repr ((C i).value (a.point i) d),
   (b d.val.2.1).repr ((a.point i).point.2.val.val.val d))

/-- No information in the strict composition is lost by expanding at the vertices. -/
theorem entries_injective : Function.Injective (entries b C S) := by
  intro a a' h
  apply Glue.ext
  funext i
  apply Fiber.Object.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext d
    exact (b d.val.2.1).repr.injective (congrArg Prod.fst (congrFun (congrFun h i) d))
  · apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext d
    exact (b d.val.2.1).repr.injective (congrArg Prod.snd (congrFun (congrFun h i) d))

/-- Decoding an admissible array recovers the object with both supports. -/
def decode : ↥(Set.range (entries b C S)) ≃ Glue C S :=
  (Equiv.ofInjective (entries b C S) (entries_injective b C S)).symm

/-- The strict composition written in the vertex bases, with all arrows
of the original action groupoid between the represented objects. -/
abbrev Display := InducedCategory (Glue C S) (decode b C S)

/-- Recover both entries at their original name. -/
theorem decoded (a : Display b C S) :
    entries b C S (decode b C S a) = (show Set.range (entries b C S) from a).val :=
  congrArg Subtype.val ((decode b C S).symm_apply_apply a)

end SHIGURE.Ariadne.Recode
