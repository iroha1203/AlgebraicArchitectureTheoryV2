import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingData

/-! # Restricting uniform readings on the intersection diagram -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable {A B : Set (V ⊕ E)}
variable {R : Type w} [CommRing R]

/-- Forget the scalar components on omitted vertices. -/
def cutScalar (h : A ⊆ B) : scalars R B →+* scalars R A where
  toFun f := ⟨fun v => f.val ⟨v.val,h v.property⟩,fun _ _ => f.property _ _⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Under either vertex identification the restriction is the identity. -/
theorem cut_scalarAt (h : A ⊆ B) (v : Point A) (w : Point B) (f : scalars R B) :
    scalarAt v (cutScalar h f) = scalarAt w f := f.property _ _

/-- Restriction of a constant reading includes the case of an empty target. -/
theorem cut_write (h : A ⊆ B) (a : R) : cutScalar h (write B a) = write A a := rfl

/-- A ring of observations for every intersection. -/
def observations (U : I → Set (V ⊕ E)) : (Region U)ᵒᵖ ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of (scalars ℤ X.unop.val)
  map f := CommRingCat.ofHom (cutScalar (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The common integer ring in the nonempty case of Section 12.4. -/
def integersAt {G : Graph V E} {U : I → Set (V ⊕ E)} (H : G.Cover U)
    (X : Region U) (h : X.val.Nonempty) : (observations U).obj (op X) ≃+* ℤ :=
  scalarAt ⟨_,(vertex (H.region X) h).choose_spec⟩

end Graph
end SHIGURE.Rotation
