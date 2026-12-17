import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicData

/-! # Public coordinates away from the subdivided edge in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
open Partition
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
variable (L : Layout K) (h : e ∈ L.always) (O : Set (Edge V)) (U : Closed K)
  (out : e ∈ U.edges → e ∉ O)

include h out

/-- Every public edge in this region survives on its original name. -/
theorem unsplit_public (d : Edge V) (hd : d ∈ U.edges) (hp : d ∈ publicEdges L O) :
    d ≠ e := by
  rintro rfl
  exact exclusive L O d ⟨h, out hd⟩ hp

/-- On the old piece these readings determine the whole public value. -/
theorem public_old_ext (z w : Public k L O U R)
    (eq : ∀ (b : Rest e) (hb : b.val ∈ U.edges), b.val ∈ publicEdges L O →
      z.val.val ⟨b.val, hb⟩ = w.val.val ⟨b.val, hb⟩) : z = w := by
  apply Subtype.ext
  apply Subtype.ext
  funext a
  by_cases hp : a.val ∈ publicEdges L O
  · exact eq ⟨a.val, unsplit_public L h O U out a.val a.property hp⟩ a.property hp
  · exact (z.property a hp).trans (w.property a hp).symm

/-- The same readings determine every public value on the subdivided
piece, since neither segment can be public in the piece. -/
theorem public_new_ext (z w : Public k (layout e L) (project e ⁻¹' O) (part e U) F.selection)
    (eq : ∀ (b : Rest e) (hb : b.val ∈ U.edges), b.val ∈ publicEdges L O →
      z.val.val ⟨keep e b, hb⟩ = w.val.val ⟨keep e b, hb⟩) : z = w := by
  apply Subtype.ext
  apply Subtype.ext
  funext a
  by_cases hp : project e a.val ∈ publicEdges L O
  · let b : Rest e := ⟨project e a.val, unsplit_public L h O U out _ a.property hp⟩
    have he : a = (⟨keep e b, a.property⟩ : (part e U).edges) :=
      Subtype.ext ((project_eq e a.val b).mp rfl)
    rw [he]
    exact eq b a.property hp
  · exact (z.property a hp).trans (w.property a hp).symm

end Factor

end SHIGURE.Ariadne.Subdivision
