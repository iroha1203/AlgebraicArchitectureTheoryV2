import Formal.SHIGURE.Part4.Ariadne.FiberActual

/-! # Public values realized by local solutions in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {K : Cells.{u,v,s,r} V}

namespace Factor
universe o

/-- Under the linearity and fixed frame hypotheses of Theorem 11.7,
the public relation in (11.9) is the projection of all local solutions.
This criterion applies on either side of the subdivision in Theorem 11.12. -/
theorem relation_iff (k : Type o) [Field k] [∀ x, Module k (R.A x)]
    (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1), R.edgeRho d (r • a) = r • R.edgeRho d a)
    (L : Layout K) (O : Set (Edge V)) (U : Closed K) (H : Frame K R) (hf : L.P.Fixed H)
    (z : Partition.Public k L O U R) :
    z ∈ Fiber.relation (Blocks.actual k lin L O U H hf) ↔
      ∃ a : LocalSolution H L.P U, (Partition.split k L O U R a.h).2 = z := by
  rw [Fiber.mem_iff]
  constructor
  · rintro ⟨x, hx⟩
    let u : Fiber.Solution (Blocks.actual k lin L O U H hf) :=
      ⟨(x, z), eq_sub_iff_add_eq.mp hx⟩
    refine ⟨Fiber.unsplit k lin L O U H hf u, ?_⟩
    rw [Fiber.unsplit_apply]
    exact congrArg Prod.snd ((Partition.split k L O U R).apply_symm_apply (x, z))
  · rintro ⟨a, rfl⟩
    rw [← Fiber.unsplit_symm k lin L O U H hf a]
    let u := (Fiber.unsplit k lin L O U H hf).symm a
    exact ⟨u.val.1, eq_sub_iff_add_eq.mpr u.property⟩

/-- Retain both linear blocks and replace only the right hand side.
This lets us test every value with the very same elimination map. -/
def retarget {k X Z Y B : Type*} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Z] [Module k Z] [AddCommGroup Y] [Module k Y]
    [AddCommGroup B] [Module k B] (S : Blocks.System k X Z Y B) (r : Y) :
    Blocks.System k X Z Y B := { S with r := r }

/-- With an arbitrary relative target and the original two blocks,
the projected relation still means existence of an actual preimage. -/
theorem target_iff (k : Type o) [Field k] [∀ x, Module k (R.A x)]
    (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1), R.edgeRho d (r • a) = r • R.edgeRho d a)
    (L : Layout K) (O : Set (Edge V)) (U : Closed K) (H : Frame K R) (hf : L.P.Fixed H)
    (r : LocalKernel.C2 L.P U R) (z : Partition.Public k L O U R) :
    z ∈ Fiber.relation (retarget (Blocks.actual k lin L O U H hf) r) ↔
      ∃ a : LocalKernel.C1 L.P U R, LocalKernel.d1 L.P U R a = r ∧
        (Partition.split k L O U R a).2 = z := by
  rw [Fiber.mem_iff]
  let Q := Partition.split k L O U R
  have eq (x : Partition.Private k L O U R) (w : Partition.Public k L O U R) :
      (Blocks.actual k lin L O U H hf).D x + (Blocks.actual k lin L O U H hf).F w =
        LocalKernel.d1 L.P U R (Q.symm (x,w)) :=
    Blocks.actual_equation k lin L O U H hf x w
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨Q.symm (x,z), (eq x z).symm.trans (eq_sub_iff_add_eq.mp hx),
      congrArg Prod.snd (Q.apply_symm_apply (x,z))⟩
  · rintro ⟨a,ha,rfl⟩
    refine ⟨(Q a).1, eq_sub_iff_add_eq.mpr ((eq (Q a).1 (Q a).2).trans ?_)⟩
    rw [Prod.mk.eta, Q.symm_apply_apply]
    exact ha

end Factor

end SHIGURE.Ariadne.Subdivision
