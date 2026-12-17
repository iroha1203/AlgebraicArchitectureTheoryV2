import Formal.SHIGURE.Part4.Ariadne.TowerScopeFixed

/-! # The permitted cochains in Construction 11.20 -/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n'
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y z : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}

variable {T : Triple p q p' q' X Y}
  (L : Layout K) (S : Set L.Candidate)

/-- Zero on every forbidden candidate is preserved by its target map. -/
theorem permitted (T : Triple p q p' q' X Y) (R' : Selection p' q' Y)
    {a : R.C1} (ha : a ∈ L.C1 R S) : map1 T R R' a ∈ L.C1 R' S := by
  refine ⟨(fixed1 T R R' L.P ⟨a, ha.1⟩).property, ?_⟩
  intro e he
  change phi T R R' _ (a e.val) = 0
  rw [ha.2 e he, map_zero]

/-- The degree-one comparison on a permission set. -/
def scoped1 (T : Triple p q p' q' X Y) (R : Selection p q X) (R' : Selection p' q' Y) :
    L.C1 R S →+ L.C1 R' S :=
  ((map1 T R R').comp (L.C1 R S).subtype).codRestrict _
    fun a => permitted L S T R' a.property

/-- A reidentification is allowed by the image of its differential,
even at a vertex incident to forbidden edges. -/
theorem Preserves.vertex (h : Preserves T H H') {b : R.C0} (hb : b ∈ L.C0 R S) :
    map0 T R R' b ∈ L.C0 R' S := by
  refine ⟨(fixed0 T R R' L.P ⟨b, hb.1⟩).property, ?_⟩
  change R'.d0 (map0 T R R' b) ∈ L.C1 R' S
  rw [← h.d0]
  exact permitted L S T R' hb.2

/-- The degree-zero comparison on a permission set. -/
def Preserves.scoped0 (h : Preserves T H H') : L.C0 R S →+ L.C0 R' S :=
  ((map0 T R R').comp (L.C0 R S).subtype).codRestrict _
    fun b => h.vertex L S b.property

end SHIGURE.Ariadne.TowerMap
