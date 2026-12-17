import Formal.SHIGURE.Part4.Ariadne.ExportedData

/-! # Vertex labels in the generated comparison of Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Exported
open Rename Relabel Assembly
open CategoryTheory
universe u v w t i j m n r s u' v' r' s' l o h z e f l' o'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
  {C : Comparison H H'} {L : Layout K} {M : Layout K'}
variable {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {k' : Type o'} [Field k'] [∀ x, Module k' (T.A x)]
  {J : Type l} {J' : Type l'}
  (F : J → Chart k L H)
  (pF : ∀ i j, j ≠ i → (F j).U.edges ⊆ (F i).O)
  (cF : Closed.Covers (fun i => (F i).U))
  (G : J' → Chart k' M H')
  (pG : ∀ i j, j ≠ i → (G j).U.edges ⊆ (G i).O)
  (cG : Closed.Covers (fun i => (G i).U))
  (D : Marking C L M) (S : Set L.Candidate)

/-- Theorem 11.9 API for `forward`. In the two kernel coordinate systems
the original vertex isomorphism acts on each reidentification by conjugation. -/
theorem forward_vertex {A B' : Repair H L S} (f : A ⟶ B') (x : V) :
    ((forward D S).map f).vertex (C.names.vertex x) =
      Conjugate.kernel R T (C.j x) (f.vertex x) := by
  change (T.coordinates (C.names.vertex x)).symm
    (Additive.ofMul ((Relabel.arrows D S A B' f).app (C.names.vertex x))) =
    (T.coordinates (C.names.vertex x)).symm ((Conjugate.vertical p (C.j x)).toAdditive
      ((R.coordinates x) ((R.coordinates x).symm (Additive.ofMul (f.app x)))))
  rw [AddEquiv.apply_symm_apply]
  exact congrArg (fun a => (T.coordinates (C.names.vertex x)).symm (Additive.ofMul a))
    (Relabel.app D S f x)

/-- Theorem 11.9. For the two chart families of Theorem 11.7, choose
any members containing the corresponding vertices. The transferred local
arrow carries the conjugated label, including at isolated vertices. -/
theorem transfer_vertex {a b : Glue F S} (f : a ⟶ b) (i : J) (i' : J') (x : V)
    (hx : x ∈ (F i).U.vertices) (hx' : C.names.vertex x ∈ (G i').U.vertices) :
    (Fiber.label (((transfer F pF cF G pG D S).map f).part i')).val
        ⟨C.names.vertex x, hx'⟩ =
      Conjugate.kernel R T (C.j x) ((Fiber.label (f.part i)).val ⟨x, hx⟩) := by
  let g := (Unify.recover F pF cF S).map f
  change (Fiber.label ((Unify.project (G i') (scope D S)).map ((forward D S).map g))).val
    ⟨C.names.vertex x, hx'⟩ = _
  exact (Unify.vertex (G i') ((forward D S).map g) ⟨C.names.vertex x, hx'⟩).trans
    ((forward_vertex D S g x).trans (congrArg (Conjugate.kernel R T (C.j x))
      (Unify.recover_label F pF cF f i ⟨x, hx⟩)))

end SHIGURE.Ariadne.Exported
