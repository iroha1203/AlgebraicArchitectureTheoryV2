import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicProjection
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicCriterion
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearTransport
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameFixed

/-! # The public relations of Theorem 11.12 -/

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

/-- Theorem 11.12. The cokernel test of (11.9) on the public values
of a closed piece is preserved and reflected, even for empty fibers. -/
theorem public_iff (z : Public k (layout e L) (project e ⁻¹' O) (part e U) F.selection) :
    z ∈ Fiber.relation (Blocks.actual k (F.linear k lin) (layout e L) (project e ⁻¹' O)
        (part e U) (F.frame H) ((F.fixed_iff H L.P).mpr hf)) ↔
      F.publicLine k L h O U out z ∈ Fiber.relation (Blocks.actual k lin L O U H hf) := by
  rw [relation_iff, relation_iff]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_, (F.public_projection k L h O U out H a).symm⟩
  · rintro ⟨a,ha⟩
    refine ⟨(F.localSolutions L h U H).symm (a,0), (F.publicLine k L h O U out).injective ?_⟩
    exact (F.public_restore k L h O U out H a 0).trans ha

/-- Theorem 11.12. Identify the whole public relation Rᵢ, before
any one permission set is chosen or any internal section is fixed. -/
theorem public_relation :
    Fiber.relation (Blocks.actual k (F.linear k lin) (layout e L) (project e ⁻¹' O)
        (part e U) (F.frame H) ((F.fixed_iff H L.P).mpr hf)) =
      F.publicLine k L h O U out ⁻¹' Fiber.relation (Blocks.actual k lin L O U H hf) :=
  Set.ext (F.public_iff k L h O U out lin H hf)

/-- The same identification compares the two independently generated
relations for every relative right hand side. This also handles
incompatible targets and records the whole public value. -/
theorem target_relation (r : LocalKernel.C2 L.P U R) :
    Fiber.relation (retarget (Blocks.actual k (F.linear k lin) (layout e L) (project e ⁻¹' O)
      (part e U) (F.frame H) ((F.fixed_iff H L.P).mpr hf)) ((F.localFaces L U).symm r)) =
    F.publicLine k L h O U out ⁻¹'
      Fiber.relation (retarget (Blocks.actual k lin L O U H hf) r) := by
  ext z
  rw [Set.mem_preimage, target_iff, target_iff]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_, (F.local_equation L h U r a).mp ha, (F.public_fold k L h O U out a).symm⟩
  · rintro ⟨a,ha,hz⟩
    have eq : F.foldLocal L h U (F.unfoldLocal L h U a 0) = a :=
      congrArg Prod.fst (F.fold_unfold L h U a 0)
    refine ⟨F.unfoldLocal L h U a 0, (F.local_equation L h U r _).mpr ?_,
      (F.publicLine k L h O U out).injective ?_⟩
    · rw [eq]
      exact ha
    · rw [F.public_fold, eq]
      exact hz

end Factor

end SHIGURE.Ariadne.Subdivision
