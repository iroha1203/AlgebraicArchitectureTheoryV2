import Formal.SHIGURE.Part4.Ariadne.SubdivisionFiberData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeRestrict

/-! # Internal columns of the local problem in Theorem 11.12 -/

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
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
variable (H : Frame K R) (hf : L.P.Fixed H)

/-- Restrict linear coordinates to conditions on the first component. -/
def linearPair {G : Type u} {Y : Type v} {A : Type w}
    [AddCommGroup G] [AddCommGroup Y] [AddCommGroup A] [Module k G] [Module k Y] [Module k A]
    (E : G ≃ₗ[k] Y × A) (P : Submodule k G) (Q : Submodule k Y)
    (h : ∀ x, x ∈ P ↔ (E x).1 ∈ Q) : P ≃ₗ[k] Q × A :=
  { restrictPair E.toAddEquiv P.toAddSubgroup Q.toAddSubgroup h with
    map_smul' := fun r x => Prod.ext
      (Subtype.ext (congrArg Prod.fst (map_smul E r x.val)))
      (congrArg (fun p : Y × A => p.2) (map_smul E r x.val)) }

/-- The kernel of projection is precisely the supported internal space. -/
theorem private_iff (a : Space.C1 k L.P U R) :
    a ∈ Private k L O U R ↔ (split k L O U R a).2 = 0 := by
  have hs (x : Private k L O U R) : (split k L O U R).symm (x, 0) = x.val :=
    add_zero x.val
  constructor
  · intro ha
    exact congrArg Prod.snd (((split k L O U R).symm_apply_eq).mp (hs ⟨a, ha⟩)).symm
  · intro ha
    have eq := (split k L O U R).symm_apply_apply a
    generalize split k L O U R a = p at ha eq
    obtain ⟨x, z⟩ := p
    change z = 0 at ha
    subst z
    rw [hs] at eq
    exact eq ▸ x.property

include lin out in
/-- Under the nonsharing condition the extra parameter is private,
including the case where the piece contains neither segment. -/
def privateLine : Private k (layout e L) (project e ⁻¹' O) (part e U) F.selection ≃ₗ[k]
    Private k L O U R × F.supplement k U :=
  linearPair k (F.localEdgeLine k L h U lin) _ _ (by
    intro a
    rw [private_iff, private_iff]
    change _ ↔ (split k L O U R (F.foldLocal L h U a)).2 = 0
    rw [← F.public_fold k L h O U out]
    exact (map_eq_zero_iff _ (F.publicLine k L h O U out).injective).symm)

end Factor

end SHIGURE.Ariadne.Subdivision
