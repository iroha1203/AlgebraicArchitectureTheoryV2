import Formal.SHIGURE.Part4.DeformationsObstructions.LoopLocal

/-! # The group presheaf of Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C]
namespace Local
variable (L : Local.{u,v,r,z} C)

/-- The restriction homomorphism on actual automorphism groups. -/
def restriction {X Y : Cᵒᵖ} (f : X ⟶ Y) : Aut (L.pt X) →* Aut (L.pt Y) where
  toFun a := asIso (L.cut f a.hom)
  map_one' := Aut.ext (L.cut_id f)
  map_mul' a b := Aut.ext (L.cut_comp f b.hom a.hom)

/-- The presheaf Aᵢ on the domain of a local realization. -/
def groups : Cᵒᵖ ⥤ GrpCat.{z} where
  obj X := GrpCat.of (Aut (L.pt X))
  map f := GrpCat.ofHom (L.restriction f)
  map_id X := by
    apply GrpCat.hom_ext
    exact MonoidHom.ext fun a => Aut.ext (L.self a.hom)
  map_comp f g := by
    apply GrpCat.hom_ext
    exact MonoidHom.ext fun a => Aut.ext (L.chain f g a.hom)

/-- In a groupoid the arrow itself determines the inverse. -/
def forgetIso : L.groups ⋙ forget GrpCat ≅ L.arrows :=
  NatIso.ofComponents (fun X =>
    { hom := ↾(fun a : Aut (L.pt X) => a.hom)
      inv := ↾(fun a : L.pt X ⟶ L.pt X => asIso a)
      hom_inv_id := by ext a; exact Aut.ext rfl
      inv_hom_id := rfl }) (fun _ => rfl)

/-- Descent of arrows implies the sheaf condition on the underlying
sets of the local automorphism groups. -/
theorem sheaf (J : GrothendieckTopology C) (h : Presheaf.IsSheaf J L.arrows) :
    Presheaf.IsSheaf J (L.groups ⋙ forget GrpCat) :=
  (Presheaf.isSheaf_of_iso_iff L.forgetIso).mpr h

end Local

end SHIGURE.Banded.Loop
