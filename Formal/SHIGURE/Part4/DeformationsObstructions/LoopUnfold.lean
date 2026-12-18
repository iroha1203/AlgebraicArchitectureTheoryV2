import Formal.SHIGURE.Part4.DeformationsObstructions.LoopCompare

/-! # Recovering matching arrows in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} [Groupoid.{w} D.G]
namespace View
variable (V : View D) {x y : D.G}
open Fixed
variable [LinearOrder I] (g : Transitions D) (e : Identification D x) (d : Identification D y)

/-- Transfer a comparison back to the local restrictions of x and y. -/
def unpack (f : induced g e ⟶ induced g d) : Pieces D x y :=
  fun i => e i ≫ component f i ≫ inv (d i)

omit [Groupoid D.G] in
/-- Evaluate the comparison on one member in the original coordinates. -/
theorem unpack_apply (f : induced g e ⟶ induced g d) (i : I) :
    unpack g e d f i = e i ≫ component f i ≫ inv (d i) := rfl

omit [Groupoid D.G] in
/-- Take a comparison back to the original objects over a smaller region. -/
theorem cut_unpack (f : induced g e ⟶ induced g d)
    {A : Region U} {i : I} (hi : A ≤ piece U i) :
    D.cut hi (unpack g e d f i) =
      e.read hi ≫ atVertex (Arrow.app f) hi ≫ inv (d.read hi) := by
  rw [unpack,D.cut_comp,D.cut_comp,D.cut_inv]
  rfl

omit [Groupoid D.G] in
/-- Commutativity of the squares gives precisely matching local arrows. -/
theorem unpack_match (f : induced g e ⟶ induced g d) : Match (unpack g e d f) := by
  intro A i j hi hj
  have h := Arrow.square f hi hj
  rw [edges_induced,edges_induced,entry_induced,entry_induced] at h
  rw [cut_unpack,cut_unpack]
  apply (cancel_epi (inv (e.read hj))).mp
  apply (cancel_mono (d.read hi)).mp
  simpa only [Category.assoc,IsIso.inv_hom_id_assoc,IsIso.inv_hom_id,Category.comp_id] using h

end View

end SHIGURE.Banded.Loop
