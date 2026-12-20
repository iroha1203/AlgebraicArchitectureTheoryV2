import Formal.SHIGURE.Part3.ConstrainedChanges.ConditionalChangePseudofunctor

/-! # Admissible records with moving input and endpoint

## Implementation notes

In Construction 20.5 the comparison called β goes from the endpoint of a transported
record to the transported endpoint. Construction 8.8's `FamilyComparison` already has
this variance. We use its coherence for the actual admissible record groupoids.
The selected input is written in the inverse direction, as required by the
right leg of the categorical pullback. This allows arbitrary coefficient arrows
in the base and specializes to the inverse of the input isomorphism at fixed
coefficients. Treating the two comparisons as equalities would restrict the rules.
-/

universe b h v u w m

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory SHIGURE.ConstrainedChanges

/-- The primitive categorical data of Construction 20.5 before imposing a
value condition. A base object specifies an input and its coefficients.
The two laws for the input are its unit and composition squares. -/
structure Records (U : Type b) [Category.{h} U] where
  /-- The independent record groupoids and the specified transports `T` of Chapter 8. -/
  changes : Pseudofunctor (LocallyDiscrete U) Cat.{v,u}
  /-- Comparisons of records, including their retained witnesses, are invertible. -/
  groupoid (a : U) : IsGroupoid (changes.obj ⟨a⟩)
  /-- The ambient models, with the specified changes of coefficients. -/
  models : Pseudofunctor (LocallyDiscrete U) Cat.{w,m}
  /-- The chosen endpoint, including the natural comparisons β and their coherence. -/
  endpoint : FamilyComparison changes models
  /-- The realization selected at each input. -/
  input (a : U) : models.obj ⟨a⟩
  /-- Comparison of the selected realization with the transported one. -/
  mark {a b : U} (τ : a ⟶ b) :
    input b ≅ (models.map τ.toLoc).toFunctor.obj (input a)
  /-- Transport along the identity uses the given model unit. -/
  unit (a : U) : (mark (𝟙 a)).hom ≫
    (models.mapId ⟨a⟩).hom.toNatTrans.app (input a) = 𝟙 _
  /-- Successive input comparisons agree through the model compositor. -/
  comp {a b c : U} (τ : a ⟶ b) (σ : b ⟶ c) :
    (mark (τ ≫ σ)).hom ≫
      (models.mapComp τ.toLoc σ.toLoc).hom.toNatTrans.app (input a) =
    (mark σ).hom ≫ (models.map σ.toLoc).toFunctor.map (mark τ).hom

namespace Records

attribute [instance] groupoid

variable {U : Type b} [Category.{h} U] (R : Records.{b,h,v,u,w,m} U)

/-- Construction 20.5 selects a point of the actual family of models
over every input. The naturality square and its coherence come from the
input comparisons, independently of all evaluations. -/
def point : FamilyComparison (terminalGroupoidFamily (B := U)) R.models where
  app a := (Functor.const _).obj (R.input a)
  naturality τ := NatIso.ofComponents (fun _ => R.mark τ) (by intros; simp)
  unit a _ := R.unit a
  composition τ σ _ := by
    dsimp
    rw [Category.id_comp]
    exact R.comp τ σ

/-- Chapter 8's first pullback at the specified input. The endpoint
identification remains an argument of the evaluation in Construction 20.5. -/
abbrev Marked (a : U) := EndpointFiber (R.endpoint.app a) (R.input a)

/-- The family of marked admissible records before restricting values. -/
abbrev markedFamily :=
  endpointChangeFamily R.changes R.models R.endpoint R.point

/-- The comparison β, transport of α, and action on the realization, in
the order in which they occur in the transported equation (20.2a). -/
def carryIso {a b : U} (τ : a ⟶ b) (c : R.changes.obj ⟨a⟩)
    (α : (R.endpoint.app a).obj c ≅ R.input a) :
    (R.endpoint.app b).obj ((R.changes.map τ.toLoc).toFunctor.obj c) ≅ R.input b :=
  (R.endpoint.naturality τ).app c ≪≫
    (R.models.map τ.toLoc).toFunctor.mapIso α ≪≫ (R.mark τ).symm

/-- Transport on marked records, including every compatible comparison. -/
abbrev carry {a b : U} (τ : a ⟶ b) : R.Marked a ⥤ R.Marked b :=
  (R.markedFamily.map τ.toLoc).toFunctor

/-- The first component of the transported record is precisely `T τ c`. -/
theorem carry_obj_fst {a b : U} (τ : a ⟶ b) (x : R.Marked a) :
    ((R.carry τ).obj x).fst = (R.changes.map τ.toLoc).toFunctor.obj x.fst := rfl

/-- The marked pullback of Chapter 8 transports the endpoint by exactly
the comparison in (20.2a), with no closure under endpoint replacement assumed. -/
theorem carry_obj_iso {a b : U} (τ : a ⟶ b) (x : R.Marked a) :
    ((R.carry τ).obj x).iso = R.carryIso τ x.fst x.iso := rfl

/-- The comparison of records is acted on by the specified record functor. -/
theorem carry_map_fst {a b : U} (τ : a ⟶ b) {x y : R.Marked a} (γ : x ⟶ y) :
    ((R.carry τ).map γ).fst = (R.changes.map τ.toLoc).toFunctor.map γ.fst := rfl

end Records

end SHIGURE.SolutionFamily
