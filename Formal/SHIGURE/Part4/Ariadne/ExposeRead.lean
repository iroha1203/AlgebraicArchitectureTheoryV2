import Formal.SHIGURE.Part4.Ariadne.ExposeData
import Formal.SHIGURE.Part4.Ariadne.RelabelInverse

/-! # Reading a given family of edges and vertices in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Expose
open Rename Relabel
open CategoryTheory
universe u v w t i j m n r s u' v' r' s' l o h z
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
  {C : Comparison H H'} {L : Layout K} {M : Layout K'}
variable {U : Type l} {N : Type o} (a : U → Edge V) (b : N → V)

/-- Read the shared edge corrections on objects and the actual
vertical automorphisms on arrows. The two index types are arbitrary. -/
def read (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :
    Repair H L S ⥤ Reading (∀ u, R.A (a u).2.1) (∀ n, Vertical p (X (b n))) where
  obj A := ⟨fun u => A.coord (a u)⟩
  map f n := f.app (b n)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Read the renamed edges and vertices in the original shared
coordinates. Only the names and the object isomorphisms are used. -/
def renamed (C : Comparison H H') (M : Layout K') (S : Set M.Candidate) :
    Repair H' M S ⥤ Reading (∀ u, R.A (a u).2.1) (∀ n, Vertical p (X (b n))) where
  obj A := ⟨fun u => (Conjugate.kernel R T (C.j (a u).2.1)).symm
    (A.coord (C.names.edges (a u)))⟩
  map f n := (Conjugate.vertical p (C.j (b n))).symm (f.app (C.names.vertex (b n)))
  map_id _ := funext fun _ => map_one _
  map_comp _ _ := funext fun _ => map_mul _ _ _

end SHIGURE.Ariadne.Expose
