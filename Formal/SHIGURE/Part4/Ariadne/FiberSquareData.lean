import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback

/-! # Transporting specified repairs through a comparison square in Theorem 11.21 -/

noncomputable section
namespace SHIGURE.Ariadne.Endpoint
open CategoryTheory Limits ConstrainedChanges

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {P : A ⥤ B} {Q : C ⥤ D} (U : A ⥤ C) (V : B ⥤ D)
  (e : U ⋙ Q ≅ P ⋙ V) (k : B)

/-- The entire endpoint isomorphism appears in the second coordinate. -/
def coordinates (P : A ⥤ B) (k : B) : EndpointFiber P k ≃ Σ a, P.obj a ≅ k where
  toFun x := ⟨x.fst, x.iso⟩
  invFun x := endpointFiberObj P k x.1 x.2
  left_inv := by rintro ⟨a,⟨⟨⟩⟩,i⟩; rfl
  right_inv _ := rfl

/-- Compare both the source object and its specified identification. -/
def point (x : EndpointFiber P k) : EndpointFiber Q (V.obj k) :=
  endpointFiberObj Q (V.obj k) (U.obj x.fst) (e.app x.fst ≪≫ V.mapIso x.iso)

/-- The transported triangle is the image of the original one. -/
theorem triangle {x y : EndpointFiber P k} (f : x.fst ⟶ y.fst) :
    Q.map (U.map f) ≫ (point U V e k y).iso.hom =
      (e.app x.fst).hom ≫ V.map (P.map f ≫ y.iso.hom) := by
  have h := e.hom.naturality f
  dsimp only [Functor.comp_map] at h
  change Q.map (U.map f) ≫ e.hom.app y.fst ≫ V.map y.iso.hom = _
  rw [← Category.assoc, h, Category.assoc, V.map_comp]
  rfl

/-- All arrows of the endpoint fiber act by their first component. -/
def transport : EndpointFiber P k ⥤ EndpointFiber Q (V.obj k) where
  obj := point U V e k
  map {x y} f := endpointFiberHom Q _ (U.map f.fst) (by
    rw [triangle U V e k (x := x) (y := y), endpointFiber_hom_condition P k f]
    rfl)
  map_id _ := CategoricalPullback.hom_ext (U.map_id _) (Subsingleton.elim _ _)
  map_comp _ _ := CategoricalPullback.hom_ext (U.map_comp _ _) (Subsingleton.elim _ _)

end SHIGURE.Ariadne.Endpoint
