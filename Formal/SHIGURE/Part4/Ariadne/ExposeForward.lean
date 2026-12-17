import Formal.SHIGURE.Part4.Ariadne.ExposeRead

/-! # Strict preservation of the shared projection in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Expose
open Rename Relabel
open CategoryTheory
universe u v w t i j m n r s u' v' r' s' l o

/-- To compare functors into `Reading` it suffices to compare the
values on objects and the labels on arrows. The equality transports
in functor extensionality contribute identity labels. -/
theorem reading_ext {I : Type u} [Category.{v} I] {P : Type w} {G : Type t} [Group G]
    {F F' : I ⥤ Reading P G}
    (values : ∀ A, (F.obj A).value = (F'.obj A).value)
    (labels : ∀ A B (f : A ⟶ B), label (F.map f) = label (F'.map f)) :
    F = F' := by
  have h : ∀ A, F.obj A = F'.obj A := fun A =>
    congrArg (Reading.mk (G := G)) (values A)
  refine CategoryTheory.Functor.ext h ?_
  intro A B f
  change label (F.map f) =
    (label (eqToHom (h B).symm) * label (F'.map f)) * label (eqToHom (h A))
  rw [transport, transport, one_mul, mul_one, labels A B f]

variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
  {C : Comparison H H'} {L : Layout K} {M : Layout K'}
variable {U : Type l} {N : Type o} (a : U → Edge V) (b : N → V)
  (D : Marking C L M) (S : Set L.Candidate)

/-- Theorem 11.9. On each selected edge, reading the renamed
repair cancels conjugation at the target of that edge. -/
theorem shared_edge (A : Repair H L S) (u : U) :
    ((Relabel.forward D S ⋙ renamed a b C M (scope D S)).obj A).value u =
      A.coord (a u) := by
  change (Conjugate.kernel R T (C.j (a u).2.1)).symm
    ((Relabel.objects D S A).coord (C.names.edges (a u))) = _
  rw [Relabel.coordinate, Rename.corrections_apply, AddEquiv.symm_apply_apply]

/-- Theorem 11.9. Reading a reidentification at a selected vertex
recovers its actual vertical automorphism by inverse conjugation. -/
theorem shared_vertex {A A' : Repair H L S} (f : A ⟶ A') (n : N) :
    label ((Relabel.forward D S ⋙ renamed a b C M (scope D S)).map f) n =
      f.app (b n) := by
  change (Conjugate.vertical p (C.j (b n))).symm
    ((Relabel.arrows D S A A' f).app (C.names.vertex (b n))) = _
  rw [Relabel.app, MulEquiv.symm_apply_apply]

/-- Theorem 11.9. For every permission set, the primitive comparison
with matching fixed and candidate names satisfies the strict equation
β'F = β on any family of shared edges and vertices. -/
theorem shared :
    Relabel.forward D S ⋙ renamed a b C M (scope D S) = read a b H L S :=
  reading_ext (fun A => funext (shared_edge a b D S A))
    (fun _ _ f => funext (shared_vertex a b D S f))

end SHIGURE.Ariadne.Expose
