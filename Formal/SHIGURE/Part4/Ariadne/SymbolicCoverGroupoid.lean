import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverFamily

/-! # The groupoid of symbolic families in Theorem 11.11

## Implementation notes

Each component lies in the full subcategory over the common parameter.
Its inverse therefore negates the original vertex correction. Addition
and negation preserve agreement at each shared vertex, even when the
vertex has no shared incident edge. Keeping these labels retains the
automorphisms that act trivially on the public coordinates.
-/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open CategoryTheory Quiver
universe l o u v w t i j m n s r y
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {J : Type l} {P : Type y} [AddCommGroup P] [Module k P]
  {C : J → Plan k L R P} {v : P} {S : Set L.Candidate} {a b c : Family C v S}

/-- Theorem 11.11. At every permission set the symbolic comparisons
compose and invert componentwise, before evaluation in actual charts. -/
instance Family.groupoid : Groupoid (Family C v S) where
  Hom := Comparison
  id a :=
    { part := fun i => 𝟙 (a.point i)
      agree := fun _ _ _ _ _ => rfl }
  comp f g :=
    { part := fun i => f.part i ≫ g.part i
      agree := fun i j x hi hj =>
        congrArg₂ (fun y z : R.A x => y + z) (f.agree i j x hi hj) (g.agree i j x hi hj) }
  id_comp f := Comparison.ext fun i => Category.id_comp (f.part i)
  comp_id f := Comparison.ext fun i => Category.comp_id (f.part i)
  assoc f g h := Comparison.ext fun i => Category.assoc (f.part i) (g.part i) (h.part i)
  inv f :=
    { part := fun i => Groupoid.inv (f.part i)
      agree := fun i j x hi hj => congrArg (fun y : R.A x => -y) (f.agree i j x hi hj) }
  inv_comp f := Comparison.ext fun i => Groupoid.inv_comp (f.part i)
  comp_inv f := Comparison.ext fun i => Groupoid.comp_inv (f.part i)

/-- Theorem 11.11 API. Reduce an identity component to the identity in its fiber. -/
@[simp] theorem Comparison.id_part (a : Family C v S) (i : J) :
    Comparison.part (𝟙 a) i = 𝟙 (a.point i) := rfl

/-- Theorem 11.11 API. Reduce a composite component to composition in its fiber. -/
@[simp] theorem Comparison.comp_part (f : a ⟶ b) (g : b ⟶ c) (i : J) :
    (f ≫ g).part i = f.part i ≫ g.part i := rfl

/-- Theorem 11.11 API. Transport between equal symbolic families
contributes no vertex correction in any local fiber. -/
theorem Comparison.transport_label (h : a = b) (i : J) :
    (C i).vertex v (Comparison.part (eqToHom h) i) = 0 := by
  cases h
  rfl

end SHIGURE.Ariadne.Symbolic
