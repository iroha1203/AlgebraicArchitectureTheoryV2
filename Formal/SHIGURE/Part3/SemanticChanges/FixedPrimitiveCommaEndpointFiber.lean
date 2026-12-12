import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaCore
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Groupoid.Discrete

/-! # Strict endpoint fibers recover the whole native Hom

The chosen endpoints are equations in the actual model categories. A map
of the fiber lies over the identity pair, which forces the entire native
state arrow to stay fixed after transport.

## Implementation notes

The fiber is the actual strict fiber of the two endpoint projections in
Theorem 7.6. Using just a discrete category on the native maps as the
definition of the fiber would leave the endpoint condition unverified.
The readout identifies the actual fiber with that discrete category.
-/

universe u v w h j

noncomputable section

namespace SHIGURE.SemanticChanges.FixedPrimitiveChange

open CategoryTheory

variable {C : Type u} {D : Type v} [Category.{h} C] [Category.{j} D]
  {F : D ⥤ C} {State : C → D → Type w}
  (read : ∀ A B, State A B ≃ (A ⟶ F.obj B))

/-- The literal two-endpoint fiber of the primitive comparison groupoid. -/
abbrev StrictEndpointFiber (A : C) (B : D) :=
  (endpoints read).Fiber (Core.mk A, Core.mk B)

variable {A : C} {B : D}

/-- The strict object assembled from any original primitive map. -/
def strictEndpointState (state : State A B) : StrictEndpointFiber read A B :=
  ⟨⟨A, B, state⟩, rfl⟩

/-- Any native Hom supplies a strict object with both original endpoints exactly fixed. -/
def strictEndpointObject (f : A ⟶ F.obj B) : StrictEndpointFiber read A B :=
  strictEndpointState read ((read A B).symm f)

/-- Read the entire native Hom using the two strict endpoint equalities. -/
def strictEndpointHom (X : StrictEndpointFiber read A B) : A ⟶ F.obj B :=
  eqToHom (congrArg (fun p => p.1.of) X.2).symm ≫ read X.1.source X.1.target X.1.state ≫
    F.map (eqToHom (congrArg (fun p => p.2.of) X.2))

/-- Strict readout on original primitive data uses the original native map. -/
@[simp] theorem strictEndpointHom_ofState (state : State A B) :
    strictEndpointHom read (strictEndpointState read state) = read A B state := by
  change (𝟙 A) ≫ read A B state ≫ F.map (𝟙 B) = read A B state
  rw [F.map_id, Category.comp_id, Category.id_comp]

/-- Strict readout recovers an arbitrary inserted native Hom. -/
@[simp] theorem strictEndpointHom_strictEndpointObject (f : A ⟶ F.obj B) :
    strictEndpointHom read (strictEndpointObject read f) = f :=
  (strictEndpointHom_ofState read ((read A B).symm f)).trans ((read A B).apply_symm_apply f)

/-- Inserting the strict readout recovers the entire original raw fiber object. -/
@[simp] theorem strictEndpointObject_strictEndpointHom (X : StrictEndpointFiber read A B) :
    strictEndpointObject read (strictEndpointHom read X) = X := by
  rcases X with ⟨⟨A', B', state⟩, fixed⟩
  have left : A' = A := congrArg (fun p => p.1.of) fixed
  have right : B' = B := congrArg (fun p => p.2.of) fixed
  subst A'
  subst B'
  apply Subtype.ext
  change FixedPrimitiveChange.mk A B
    ((read A B).symm (strictEndpointHom read (strictEndpointState read state))) = _
  rw [strictEndpointHom_ofState, Equiv.symm_apply_apply]

/-- Strict endpoint objects recover the whole original Hom set. -/
def strictEndpointHomEquiv (A : C) (B : D) : StrictEndpointFiber read A B ≃ (A ⟶ F.obj B) where
  toFun := strictEndpointHom read
  invFun := strictEndpointObject read
  left_inv := strictEndpointObject_strictEndpointHom read
  right_inv := strictEndpointHom_strictEndpointObject read

/-- In the strict fiber of Theorem 7.6, a lift of the identity has both endpoint maps
forced by the two equalities specifying the chosen endpoints. -/
private theorem strictEndpointComparison_maps {X Y : StrictEndpointFiber read A B} (g : X ⟶ Y) :
    (endpoints read).map g.1 = eqToHom X.2 ≫ 𝟙 (Core.mk A, Core.mk B) ≫ eqToHom Y.2.symm := by
  letI : Functor.IsHomLift (endpoints read) (𝟙 (Core.mk A, Core.mk B)) g.1 := g.2
  exact IsHomLift.fac' (endpoints read) (𝟙 (Core.mk A, Core.mk B)) g.1

/-- A strict fiber comparison is uniquely determined by the forced two endpoint identities. -/
theorem strictEndpointComparison_unique {X Y : StrictEndpointFiber read A B}
    (f g : X ⟶ Y) : f = g := by
  have same := (strictEndpointComparison_maps read f).trans (strictEndpointComparison_maps read g).symm
  apply Functor.Fiber.hom_ext
  apply InducedCategory.hom_ext
  apply Core.hom_ext
  apply Comma.hom_ext
  · exact congrArg (fun q => q.1.iso.hom) same
  · exact congrArg (fun q => q.2.iso.hom) same

/-- Every strict comparison fixes the whole original model Hom. -/
theorem strictEndpointHom_invariant {X Y : StrictEndpointFiber read A B} (g : X ⟶ Y) :
    strictEndpointHom read X = strictEndpointHom read Y := by
  rcases X with ⟨⟨A₀, B₀, f⟩, fixedX⟩
  rcases Y with ⟨⟨A₁, B₁, h⟩, fixedY⟩
  have a₀ : A₀ = A := congrArg (fun p => p.1.of) fixedX
  have b₀ : B₀ = B := congrArg (fun p => p.2.of) fixedX
  have a₁ : A₁ = A := congrArg (fun p => p.1.of) fixedY
  have b₁ : B₁ = B := congrArg (fun p => p.2.of) fixedY
  subst A₀
  subst B₀
  subst A₁
  subst B₁
  have base := strictEndpointComparison_maps read g
  simp only [eqToHom_refl, Category.comp_id] at base
  have left : g.1.hom.iso.hom.left = 𝟙 A := congrArg (fun q => q.1.iso.hom) base
  have right : g.1.hom.iso.hom.right = 𝟙 B := congrArg (fun q => q.2.iso.hom) base
  have square := g.1.hom.iso.hom.w
  change g.1.hom.iso.hom.left ≫ read A B h = read A B f ≫ F.map g.1.hom.iso.hom.right at square
  rw [left, right] at square
  have compIdentity := (congrArg (fun k => read A B f ≫ k) (F.map_id B)).trans
    (Category.comp_id (read A B f))
  change strictEndpointHom read (strictEndpointState read f) =
    strictEndpointHom read (strictEndpointState read h)
  rw [strictEndpointHom_ofState, strictEndpointHom_ofState]
  exact ((Category.id_comp (read A B h)).symm.trans (square.trans compIdentity)).symm

/-- Strict endpoint readout sends each comparison to an equality of whole model arrows. -/
def strictEndpointReadout (A : C) (B : D) :
    StrictEndpointFiber read A B ⥤ Discrete (A ⟶ F.obj B) where
  obj X := Discrete.mk (strictEndpointHom read X)
  map g := Discrete.eqToHom (strictEndpointHom_invariant read g)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- With both endpoints exactly fixed, the fiber is the discrete category of all native Homs. -/
def strictEndpointEquivalence (A : C) (B : D) :
    StrictEndpointFiber read A B ≌ Discrete (A ⟶ F.obj B) where
  functor := strictEndpointReadout read A B
  inverse := Discrete.functor (strictEndpointObject read)
  unitIso := NatIso.ofComponents (fun X => eqToIso (strictEndpointObject_strictEndpointHom read X).symm)
    (fun _ => strictEndpointComparison_unique read _ _)
  counitIso := Discrete.natIso (fun f => Discrete.eqToIso (strictEndpointHom_strictEndpointObject read f.as))
  functor_unitIso_comp _ := Subsingleton.elim _ _

end SHIGURE.SemanticChanges.FixedPrimitiveChange
