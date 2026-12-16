import Formal.SHIGURE.Part4.Ariadne.AssemblyFamily

/-! # The strict gluing groupoid of (11.8)

## Implementation notes

Each arrow keeps its local comparisons. Replacing them by their edge
displacements would lose automorphisms acting trivially on the edges.
The label formulas of (11.10) make the overlap condition stable under
pointwise composition and inversion, even at isolated shared vertices.
-/

noncomputable section
namespace SHIGURE.Ariadne.Assembly
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  {C : J → Chart k L H} {S : Set L.Candidate} {a b c : Glue C S}

/-- Theorem 11.7 API. The local comparisons determine the glued arrow. -/
@[ext] theorem Arrow.ext {f g : Arrow a b} (h : ∀ i, f.part i = g.part i) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  have e : f = g := funext h
  subst g
  rfl

/-- Theorem 11.7, step 2. Strictly matching comparisons form the arrows
of the gluing groupoid at every permission set. -/
instance Glue.groupoid : Groupoid (Glue C S) where
  Hom := Arrow
  id a :=
    { part := fun i => 𝟙 (a.point i)
      agree := fun _ _ _ _ _ => rfl }
  comp f g :=
    { part := fun i => f.part i ≫ g.part i
      agree := fun i j x hi hj =>
        congrArg₂ (fun y z : R.A x => y + z) (f.agree i j x hi hj) (g.agree i j x hi hj) }
  id_comp f := Arrow.ext fun i => Category.id_comp (f.part i)
  comp_id f := Arrow.ext fun i => Category.comp_id (f.part i)
  assoc f g h := Arrow.ext fun i => Category.assoc (f.part i) (g.part i) (h.part i)
  inv f :=
    { part := fun i => Groupoid.inv (f.part i)
      agree := fun i j x hi hj => congrArg (fun y : R.A x => -y) (f.agree i j x hi hj) }
  inv_comp f := Arrow.ext fun i => Groupoid.inv_comp (f.part i)
  comp_inv f := Arrow.ext fun i => Groupoid.comp_inv (f.part i)

/-- API for (11.8). Reduce an identity component to the local identity. -/
@[simp] theorem Arrow.id_part (a : Glue C S) (i : J) :
    Arrow.part (𝟙 a) i = 𝟙 (a.point i) := rfl

/-- API for (11.8). Reduce a composite component to local composition. -/
@[simp] theorem Arrow.comp_part (f : a ⟶ b) (g : b ⟶ c) (i : J) :
    (f ≫ g).part i = f.part i ≫ g.part i := rfl

/-- API for (11.8). The chosen inverse uses the local groupoid inverse. -/
theorem Arrow.inv_part (f : a ⟶ b) (i : J) :
    (Groupoid.inv f).part i = Groupoid.inv (f.part i) := rfl

/-- API for (11.8). Reduce an inverse component to the local categorical inverse. -/
@[simp] theorem Arrow.category_inv_part (f : a ⟶ b) (i : J) :
    (CategoryTheory.inv f).part i = CategoryTheory.inv (f.part i) := by
  rw [← Groupoid.inv_eq_inv f, Arrow.inv_part, Groupoid.inv_eq_inv]

end SHIGURE.Ariadne.Assembly
