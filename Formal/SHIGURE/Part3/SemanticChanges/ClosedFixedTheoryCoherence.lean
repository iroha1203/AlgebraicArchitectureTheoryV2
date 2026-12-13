import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryPullback

/-! # Strict pullback and its identity-carrier comparisons

Definition 2.2 fixes the whole closed reduct. Setting 7.1's comparisons are
constructed for every quotient interpretation satisfying the under triangle.

## Implementation notes

The actual model functor proves the object and arrow equalities. Proof
irrelevance then lifts them through fixed-model data. The comparisons use
`eqToIso` on these proved equalities, rather than choosing new model maps.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.ClosedFixedTheory

open CategoryTheory

variable {K : Signature.{u}} {P Q R : ClosedFixedTheory K} (D : Structure K)

/-- Setting 7.1 coherence helper. Definition 2.2 adds a proof of reduct equality to the model, so
model equality suffices for strict pullback laws. -/
private theorem fixedModel_ext {A B : P.fixedModels D} (h : A.model = B.model) :
    A = B := by
  cases A
  cases B
  cases h
  rfl

/-- Faithful forgetting reflects functor equality when fixed objects are retained. -/
private theorem functor_eq_of_forget {C : Type*} [Category* C]
    {F G : C ⥤ P.fixedModels D}
    (h : F ⋙ FixedModel.forget = G ⋙ FixedModel.forget) : F = G := by
  refine Functor.ext (fun A => fixedModel_ext D (Functor.congr_obj h A)) ?_
  intro A B g
  apply (FixedModel.forget (T := P.theory) (names := P.names) (data := D)).map_injective
  simpa only [Functor.map_comp, eqToHom_map] using Functor.congr_hom h g

/-- Setting 7.1: identity pullback is the actual identity on all fixed models and maps. -/
theorem pullback_id (P : ClosedFixedTheory K) :
    pullback D (𝟙 P) = 𝟭 (P.fixedModels D) := by
  apply functor_eq_of_forget D
  rw [pullback_forget, Hom.theoryHom_id, Theory.modelPullback_id]
  rfl

/-- Setting 7.1: every composite interpretation has the strict successive pullback. -/
theorem pullback_comp (f : Hom P Q) (g : Hom Q R) :
    pullback D (f ≫ g) = pullback D g ⋙ pullback D f := by
  apply functor_eq_of_forget D
  calc
    _ = FixedModel.forget ⋙ Theory.modelPullback (Hom.theoryHom (f ≫ g)) :=
      pullback_forget D (f ≫ g)
    _ = FixedModel.forget ⋙ (Theory.modelPullback g.theoryHom ⋙
        Theory.modelPullback f.theoryHom) := by
      rw [Hom.theoryHom_comp, Theory.modelPullback_comp]
    _ = _ := rfl

/-- The identity comparison has Setting 7.1's direction `Id → id*`. -/
def eta (P : ClosedFixedTheory K) :
    𝟭 (P.fixedModels D) ≅ pullback D (𝟙 P) :=
  eqToIso (pullback_id D P).symm

/-- The composition comparison has Setting 7.1's direction `g* ⋙ f* → (f ≫ g)*`. -/
def kappa (f : Hom P Q) (g : Hom Q R) :
    pullback D g ⋙ pullback D f ≅ pullback D (f ≫ g) :=
  eqToIso (pullback_comp D f g).symm

/-- Equality transport on fixed models forgets to equality transport on actual models. -/
theorem eqToHom_modelHom {A B : P.fixedModels D} (h : A = B) :
    FixedModel.Hom.modelHom (eqToHom h) = eqToHom (congrArg FixedModel.model h) := by
  cases h
  rfl

/-- Equality transport fixes every carrier by the cast derived from object equality. -/
theorem eqToHom_apply {A B : P.fixedModels D} (h : A = B)
    (s : P.theory.signature.SortType) (x : A.model.obj.carrier s) :
    (FixedModel.Hom.modelHom (eqToHom h)).hom.onSort s x =
      cast (congrArg (fun A : P.fixedModels D => A.model.obj.carrier s) h) x := by
  rw [eqToHom_modelHom]
  exact Model.eqToHom_apply (congrArg FixedModel.model h) s x

/-- The unit's object comparison is derived from strict identity pullback. -/
theorem eta_hom_app (P : ClosedFixedTheory K) (A : P.fixedModels D) :
    (eta D P).hom.app A = eqToHom (Functor.congr_obj (pullback_id D P).symm A) := by
  simp only [eta, eqToIso.hom, CategoryTheory.eqToHom_app]

/-- The inverse unit uses the reverse derived object equality. -/
theorem eta_inv_app (P : ClosedFixedTheory K) (A : P.fixedModels D) :
    (eta D P).inv.app A = eqToHom (Functor.congr_obj (pullback_id D P) A) := by
  simp only [eta, eqToIso.inv, CategoryTheory.eqToHom_app]

/-- The compositor's object comparison is derived from strict composition. -/
theorem kappa_hom_app (f : Hom P Q) (g : Hom Q R) (A : R.fixedModels D) :
    (kappa D f g).hom.app A =
      eqToHom (Functor.congr_obj (pullback_comp D f g).symm A) := by
  simp only [kappa, eqToIso.hom, CategoryTheory.eqToHom_app]

/-- The inverse compositor uses the reverse derived object equality. -/
theorem kappa_inv_app (f : Hom P Q) (g : Hom Q R) (A : R.fixedModels D) :
    (kappa D f g).inv.app A =
      eqToHom (Functor.congr_obj (pullback_comp D f g) A) := by
  simp only [kappa, eqToIso.inv, CategoryTheory.eqToHom_app]

/-- On actual models the unit is the identity transported along its proved object equality. -/
theorem eta_hom_modelHom (P : ClosedFixedTheory K) (A : P.fixedModels D) :
    FixedModel.Hom.modelHom ((eta D P).hom.app A) =
      eqToHom (congrArg FixedModel.model
        (Functor.congr_obj (pullback_id D P).symm A)) := by
  rw [eta_hom_app, eqToHom_modelHom]

/-- On actual models the inverse unit is the reverse transported identity. -/
theorem eta_inv_modelHom (P : ClosedFixedTheory K) (A : P.fixedModels D) :
    FixedModel.Hom.modelHom ((eta D P).inv.app A) =
      eqToHom (congrArg FixedModel.model (Functor.congr_obj (pullback_id D P) A)) := by
  rw [eta_inv_app, eqToHom_modelHom]

/-- On actual models the compositor is the identity along the derived composition equality. -/
theorem kappa_hom_modelHom (f : Hom P Q) (g : Hom Q R) (A : R.fixedModels D) :
    FixedModel.Hom.modelHom ((kappa D f g).hom.app A) =
      eqToHom (congrArg FixedModel.model
        (Functor.congr_obj (pullback_comp D f g).symm A)) := by
  rw [kappa_hom_app, eqToHom_modelHom]

/-- On actual models the inverse compositor is the reverse transported identity. -/
theorem kappa_inv_modelHom (f : Hom P Q) (g : Hom Q R) (A : R.fixedModels D) :
    FixedModel.Hom.modelHom ((kappa D f g).inv.app A) =
      eqToHom (congrArg FixedModel.model (Functor.congr_obj (pullback_comp D f g) A)) := by
  rw [kappa_inv_app, eqToHom_modelHom]

/-- Every unit carrier component is the cast identity from the proved model equality. -/
theorem eta_hom_apply (P : ClosedFixedTheory K) (A : P.fixedModels D)
    (s : P.theory.signature.SortType) (x : A.model.obj.carrier s) :
    (FixedModel.Hom.modelHom ((eta D P).hom.app A)).hom.onSort s x =
      cast (congrArg (fun B : P.fixedModels D => B.model.obj.carrier s)
        (Functor.congr_obj (pullback_id D P).symm A)) x := by
  rw [eta_hom_app, eqToHom_apply]

/-- Every inverse unit carrier component is the reverse cast identity. -/
theorem eta_inv_apply (P : ClosedFixedTheory K) (A : P.fixedModels D)
    (s : P.theory.signature.SortType)
    (x : ((pullback D (𝟙 P)).obj A).model.obj.carrier s) :
    (FixedModel.Hom.modelHom ((eta D P).inv.app A)).hom.onSort s x =
      cast (congrArg (fun B : P.fixedModels D => B.model.obj.carrier s)
        (Functor.congr_obj (pullback_id D P) A)) x := by
  rw [eta_inv_app, eqToHom_apply]

/-- Every compositor carrier component is the cast identity from strict composition. -/
theorem kappa_hom_apply (f : Hom P Q) (g : Hom Q R) (A : R.fixedModels D)
    (s : P.theory.signature.SortType)
    (x : ((pullback D g ⋙ pullback D f).obj A).model.obj.carrier s) :
    (FixedModel.Hom.modelHom ((kappa D f g).hom.app A)).hom.onSort s x =
      cast (congrArg (fun B : P.fixedModels D => B.model.obj.carrier s)
        (Functor.congr_obj (pullback_comp D f g).symm A)) x := by
  rw [kappa_hom_app, eqToHom_apply]

/-- Every inverse compositor carrier component is the reverse cast identity. -/
theorem kappa_inv_apply (f : Hom P Q) (g : Hom Q R) (A : R.fixedModels D)
    (s : P.theory.signature.SortType)
    (x : ((pullback D (f ≫ g)).obj A).model.obj.carrier s) :
    (FixedModel.Hom.modelHom ((kappa D f g).inv.app A)).hom.onSort s x =
      cast (congrArg (fun B : P.fixedModels D => B.model.obj.carrier s)
        (Functor.congr_obj (pullback_comp D f g) A)) x := by
  rw [kappa_inv_app, eqToHom_apply]

end SHIGURE.SemanticChanges.ClosedFixedTheory
