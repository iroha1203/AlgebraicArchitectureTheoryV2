import Formal.SHIGURE.Part4.Ariadne.SubdivisionFiberPrivate
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicRelation

/-! # Internal maps and their images in Theorem 11.12 -/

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

/-- The actual internal column map evaluates the original differential
on an element with no public component. -/
theorem actual_private (x : Private k L O U R) :
    (Blocks.actual k lin L O U H hf).D x = Space.d1 k lin L.P U x.val := by
  change Space.d1 k lin L.P U (x.val + 0) = _
  rw [add_zero]

/-- The extra parameter contributes zero to all face equations. -/
theorem private_square (x : Private k (layout e L) (project e ⁻¹' O) (part e U) F.selection) :
    F.localFaceLine k L U ((Blocks.actual k (F.linear k lin) (layout e L) (project e ⁻¹' O)
      (part e U) (F.frame H) ((F.fixed_iff H L.P).mpr hf)).D x) =
      (Blocks.actual k lin L O U H hf).D (F.privateLine k L h O U out lin x).1 := by
  rw [actual_private, actual_private]
  exact F.fold_d1 L h U x.val

include out h in
/-- The internal image is preserved and reflected on all relative
faces. The inverse uses zero as the free private coordinate. -/
theorem private_range (r : Space.C2 k (layout e L).P (part e U) F.selection) :
    r ∈ LinearMap.range (Blocks.actual k (F.linear k lin) (layout e L) (project e ⁻¹' O)
      (part e U) (F.frame H) ((F.fixed_iff H L.P).mpr hf)).D ↔
    F.localFaceLine k L U r ∈ LinearMap.range (Blocks.actual k lin L O U H hf).D := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_, (F.private_square k L h O U out lin H hf x).symm⟩
  · rintro ⟨x,hx⟩
    refine ⟨(F.privateLine k L h O U out lin).symm (x,0), (F.localFaceLine k L U).injective ?_⟩
    rw [F.private_square k L h O U out lin H hf, LinearEquiv.apply_symm_apply]
    exact hx

/-- A commutative square with a free summand in the source
restricts to the same direct product on kernels. -/
def kernelPair {G : Type u} {Y : Type v} {A : Type w} {M : Type t} {N : Type i}
    [AddCommGroup G] [AddCommGroup Y] [AddCommGroup A] [AddCommGroup M] [AddCommGroup N]
    [Module k G] [Module k Y] [Module k A] [Module k M] [Module k N]
    {Z : Type j} {W : Type m} {B : Type n} {C : Type s}
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (d : Blocks.System k G Z M B) (f : Blocks.System k Y W N C)
    (E : G ≃ₗ[k] Y × A) (T : M ≃ₗ[k] N)
    (sq : ∀ x, T (d.D x) = f.D (E x).1) : Fiber.internal d ≃ₗ[k] Fiber.internal f × A :=
  linearPair k E (Fiber.internal d) (Fiber.internal f) (by
    intro x
    change d.D x = 0 ↔ f.D (E x).1 = 0
    rw [← sq]
    exact (map_eq_zero_iff _ T.injective).symm)

/-- The actual Nᵢ of (11.10) gains the complete free summand. -/
def privateKernel :
    Fiber.internal (Blocks.actual k (F.linear k lin) (layout e L) (project e ⁻¹' O)
      (part e U) (F.frame H) ((F.fixed_iff H L.P).mpr hf)) ≃ₗ[k]
    Fiber.internal (Blocks.actual k lin L O U H hf) × F.supplement k U :=
  kernelPair k (Blocks.actual k (F.linear k lin) (layout e L) (project e ⁻¹' O)
      (part e U) (F.frame H) ((F.fixed_iff H L.P).mpr hf))
    (Blocks.actual k lin L O U H hf)
    (F.privateLine k L h O U out lin) (F.localFaceLine k L U)
    (F.private_square k L h O U out lin H hf)

end Factor

end SHIGURE.Ariadne.Subdivision
