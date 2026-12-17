import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicRelation
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeCover

/-! # The public relations throughout a cover in Theorem 11.12 -/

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
universe o l
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1), R.edgeRho d (r • a) = r • R.edgeRho d a)
  (L : Layout K) (h : e ∈ L.always) (H : Frame K R) (hf : L.P.Fixed H)
  {J : Type l} (U : J → Closed K)

include h in
/-- In a family with no shared occurrence of the subdivided edge,
the linear identifications carry every Rᵢ onto its counterpart and
read all surviving public components by the original names. -/
theorem member_relation
    (unique : ∀ i j, e ∈ (U i).edges → e ∈ (U j).edges → i = j) (i : J) :
    let O := external U {i}
    let W := external (fun j => part e (U j)) {i}
    ∃ Q : Public k (layout e L) W (part e (U i)) F.selection ≃ₗ[k] Public k L O (U i) R,
      Fiber.relation (Blocks.actual k (F.linear k lin) (layout e L) W
        (part e (U i)) (F.frame H) ((F.fixed_iff H L.P).mpr hf)) =
        Q ⁻¹' Fiber.relation (Blocks.actual k lin L O (U i) H hf) ∧
      ∀ z (b : Rest e) (hb : b.val ∈ (U i).edges), b.val ∈ publicEdges L O →
        (Q z).val.val ⟨b.val, hb⟩ = z.val.val ⟨keep e b, hb⟩ := by
  intro O
  rw [external_eq]
  have out : e ∈ (U i).edges → e ∉ O := by
    intro hi he
    obtain ⟨j, hji, hj⟩ := (mem_external_singleton_iff U i e).mp he
    exact hji (unique j i hj hi)
  exact ⟨F.publicLine k L h O (U i) out,
    F.public_relation k L h O (U i) out lin H hf, F.readOld_keep k L h O (U i)⟩

end Factor

end SHIGURE.Ariadne.Subdivision
