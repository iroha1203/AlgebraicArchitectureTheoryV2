import Formal.SHIGURE.Part4.Ariadne.FiberLabels
import Formal.SHIGURE.Part4.Ariadne.FiberGroupoid

/-! # Local coordinate and recovery functors in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Fiber
open Blocks
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)
  (L : Layout K) (O : Set (Edge V)) (U : Closed K) (H : Frame K R) (e : L.P.Fixed H)
  (s : Blocks.Section (k := k) (X := Partition.Private k L O U R) (V := Space.C2 k L.P U R)
    (actual k lin L O U H e).D)

/-- The action groupoid attached to the original region and chosen section. -/
abbrev Model := Object (actual k lin L O U H e) s

/-- The original local repair gives both coordinates, including the private vector. -/
def forward : LocalRepair H L.P U ⥤ Model k lin L O U H e s where
  obj A := ⟨encode k lin L O U H e s A⟩
  map {A C} f := ⟨f.vertex, (encode_move k lin L O U H e s A C f.vertex).mpr
    (Space.comparisons k lin A C f).property⟩
  map_id _ := hom_ext rfl
  map_comp f g := hom_ext (LocalReident.vertex_comp f g)

/-- The same vertex components determine the complete commuting squares. -/
theorem vertex_ext {P : Closed K} {A C : LocalRepair H P U} {f g : A ⟶ C} (h : f.vertex = g.vertex) :
    f = g :=
  (localReidentEquiv A C).injective (LocalTranslation.ext h)

/-- The vertex sum gives a composite without unfolding the two target proofs. -/
theorem vertex_sum {P : Closed K} {A C D : LocalRepair H P U} {f : A ⟶ C} {g : C ⟶ D}
    {h : A ⟶ D} (he : h.vertex = f.vertex + g.vertex) : h = f ≫ g :=
  vertex_ext U H (he.trans (LocalReident.vertex_comp f g).symm)

/-- Recover vertical automorphisms from each original label. -/
def decodeMap {p q : Model k lin L O U H e s} (f : p ⟶ q) :
    (encode k lin L O U H e s).symm p.point ⟶ (encode k lin L O U H e s).symm q.point :=
  (Space.comparisons k lin _ _).symm ⟨label f, by
    apply (encode_move k lin L O U H e s _ _ _).mp
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact target f⟩

/-- The recovery functor retains every arrow of (11.10). -/
def backward : Model k lin L O U H e s ⥤ LocalRepair H L.P U where
  obj p := (encode k lin L O U H e s).symm p.point
  map := decodeMap k lin L O U H e s
  map_id _ := LocalReident.ext fun _ => rfl
  map_comp _ _ := vertex_sum U H rfl

end SHIGURE.Ariadne.Fiber
