import Formal.SHIGURE.Part1.LensCoordinates
import Formal.SHIGURE.Part1.LensFixed

/-! # All actual fixed-view maps of product lenses

Example 7.12 fixes a nonempty view type and permits every complement function,
including noninjective functions and empty complement types. The semantic
objects below are the original fixed-reduct models of the lens theory. Their
whole hom sets are recovered using the Part I lens-coordinate classification
and its independent fixed-model equivalence.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.CompletionExamples.ProductLens

open CategoryTheory

/-- The existing product lens as an object of the fiber over its original view type. -/
def fixedObject (V C : Type u) : Lens.Fixed V := ⟨Lens.product V C, rfl⟩

/-- The actual lens-theory model with the prescribed view reduct. -/
def model (V C : Type u) : Lens.Fixed.Semantic V :=
  Lens.Fixed.toFixedModel (fixedObject V C)

/-- Every complement function gives an actual lens map over the identity view. -/
def fixedMap (V : Type u) {C D : Type u} (r : C → D) :
    fixedObject V C ⟶ fixedObject V D :=
  let f : Lens.product V C ⟶ Lens.product V D :=
    { state := fun x => (x.1, r x.2)
      view := id
      get_comm := fun _ => rfl
      put_comm := fun _ _ => rfl }
  ⟨f, (Lens.Fixed.view_lift_iff
    (A := fixedObject V C) (B := fixedObject V D) f).2 (fun _ => rfl)⟩

/-- The complement function acts on the original state pair, retaining the view exactly. -/
@[simp] theorem fixedMap_state (V : Type u) {C D : Type u} (r : C → D) (x : V × C) :
    (fixedMap V r).val.state x = (x.1, r x.2) := rfl

/-- Every arrow of the fixed-view fiber has the identity view component. -/
theorem fixed_view (V : Type u) {C D : Type u}
    (f : fixedObject V C ⟶ fixedObject V D) (v : V) : f.val.view v = v := by
  exact (Lens.Fixed.view_lift_iff
    (A := fixedObject V C) (B := fixedObject V D) f.val).1 f.property v

/-- Read the original Part I complement coordinate at a chosen view. -/
def complementFunction (V : Type u) [Nonempty V] {C D : Type u}
    (f : fixedObject V C ⟶ fixedObject V D) : C → D := fun c =>
  ((Lens.homEquiv (L := Lens.product V C) (M := Lens.product V D)
    (Classical.choice (inferInstance : Nonempty V))
    (Classical.choice (inferInstance : Nonempty V)) f.val).2
      ⟨(Classical.choice (inferInstance : Nonempty V), c), rfl⟩).val.2

/-- The raw fixed-view state map is recovered at every input, not only at the chosen view. -/
theorem fixed_state (V : Type u) [Nonempty V] {C D : Type u}
    (f : fixedObject V C ⟶ fixedObject V D) (x : V × C) :
    f.val.state x = (x.1, complementFunction V f x.2) := by
  have h := f.val.put_comm
    (Classical.choice (inferInstance : Nonempty V), x.2) x.1
  change f.val.state (x.1, x.2) =
    (f.val.view x.1,
      (f.val.state (Classical.choice (inferInstance : Nonempty V), x.2)).2) at h
  exact h.trans (Prod.ext (fixed_view V f x.1) rfl)

/-- The Part I coordinate map recovers every supplied complement function. -/
@[simp] theorem complementFunction_fixedMap (V : Type u) [Nonempty V]
    {C D : Type u} (r : C → D) : complementFunction V (fixedMap V r) = r := rfl

/-- All fixed-view lens maps correspond to all complement functions, with whole-arrow inverse. -/
def fixedHomEquiv (V : Type u) [Nonempty V] (C D : Type u) :
    (fixedObject V C ⟶ fixedObject V D) ≃ (C → D) where
  toFun := complementFunction V
  invFun := fixedMap V
  left_inv f := by
    apply Functor.Fiber.hom_ext
    apply Lens.hom_ext
    · intro x
      exact (fixed_state V f x).symm
    · intro v
      exact (fixed_view V f v).symm
  right_inv := complementFunction_fixedMap V

/-- Identity complement functions give the whole identity lens arrow. -/
@[simp] theorem fixedMap_id (V C : Type u) : fixedMap V (id : C → C) = 𝟙 (fixedObject V C) := by
  apply Functor.Fiber.hom_ext
  apply Lens.hom_ext <;> intro x <;> rfl

/-- Complement composition agrees with composition of the whole lens arrows. -/
theorem fixedMap_comp (V : Type u) {C D E : Type u} (r : C → D) (s : D → E) :
    fixedMap V (s ∘ r) = fixedMap V r ≫ fixedMap V s := by
  apply Functor.Fiber.hom_ext
  apply Lens.hom_ext <;> intro x <;> rfl

/-- Encode the original fiber arrow as an actual fixed-reduct model arrow. -/
def modelMap (V : Type u) {C D : Type u} (r : C → D) : model V C ⟶ model V D :=
  Lens.Fixed.toFixedHom (fixedMap V r)

/-- The actual semantic state component retains the view and applies the arbitrary complement function. -/
@[simp] theorem modelMap_state (V : Type u) {C D : Type u} (r : C → D) (x : V × C) :
    (FixedModel.Hom.modelHom (modelMap V r)).hom.onSort .source x = (x.1, r x.2) := rfl

/-- The actual semantic arrow fixes the whole view sort. -/
@[simp] theorem modelMap_view (V : Type u) {C D : Type u} (r : C → D) (v : V) :
    (FixedModel.Hom.modelHom (modelMap V r)).hom.onSort .view v = v := rfl

/-- The actual semantic identity is the encoded identity function. -/
@[simp] theorem modelMap_id (V C : Type u) : modelMap V (id : C → C) = 𝟙 (model V C) := by
  change (Lens.Fixed.toModels V).map (fixedMap V id) = 𝟙 _
  rw [fixedMap_id]
  exact (Lens.Fixed.toModels V).map_id _

/-- The original fixed-model functor preserves the encoded complement composition. -/
theorem modelMap_comp (V : Type u) {C D E : Type u} (r : C → D) (s : D → E) :
    modelMap V (s ∘ r) = modelMap V r ≫ modelMap V s := by
  change (Lens.Fixed.toModels V).map (fixedMap V (s ∘ r)) =
    (Lens.Fixed.toModels V).map (fixedMap V r) ≫ (Lens.Fixed.toModels V).map (fixedMap V s)
  rw [fixedMap_comp]
  exact (Lens.Fixed.toModels V).map_comp _ _

/-- Example 7.12: the entire actual fixed-model hom set is exactly the set of all complement functions. -/
def productLensFixedHomEquiv (V : Type u) [Nonempty V] (C D : Type u) :
    (model V C ⟶ model V D) ≃ (C → D) :=
  (Lens.Fixed.modelHomEquiv (fixedObject V C) (fixedObject V D)).symm.trans
    (fixedHomEquiv V C D)

/-- The inverse correspondence returns the whole original fixed-model arrow. -/
@[simp] theorem productLensFixedHomEquiv_symm_apply (V : Type u) [Nonempty V]
    {C D : Type u} (r : C → D) :
    (productLensFixedHomEquiv V C D).symm r = modelMap V r := rfl

/-- Every complement function is read back exactly, including on empty complements. -/
@[simp] theorem productLensFixedHomEquiv_modelMap (V : Type u) [Nonempty V]
    {C D : Type u} (r : C → D) :
    productLensFixedHomEquiv V C D (modelMap V r) = r :=
  (productLensFixedHomEquiv V C D).apply_symm_apply r

/-- All actual semantic arrows have the classified state map at every original state. -/
theorem hom_state (V : Type u) [Nonempty V] {C D : Type u}
    (f : model V C ⟶ model V D) (x : V × C) :
    (FixedModel.Hom.modelHom f).hom.onSort .source x =
      (x.1, productLensFixedHomEquiv V C D f x.2) := by
  have h := congrArg (fun k : model V C ⟶ model V D =>
    (FixedModel.Hom.modelHom k).hom.onSort .source x)
      ((productLensFixedHomEquiv V C D).symm_apply_apply f)
  exact h.symm

/-- The all-arrow classification takes the actual identity to the identity complement function. -/
@[simp] theorem productLensFixedHomEquiv_id (V C : Type u) [Nonempty V] :
    productLensFixedHomEquiv V C C (𝟙 (model V C)) = id := by
  rw [← modelMap_id V C, productLensFixedHomEquiv_modelMap]

/-- Every actual semantic composite is classified by composition of its two complement functions. -/
theorem productLensFixedHomEquiv_comp (V : Type u) [Nonempty V] {C D E : Type u}
    (f : model V C ⟶ model V D) (g : model V D ⟶ model V E) :
    productLensFixedHomEquiv V C E (f ≫ g) =
      productLensFixedHomEquiv V D E g ∘ productLensFixedHomEquiv V C D f := by
  have hf := (productLensFixedHomEquiv V C D).symm_apply_apply f
  have hg := (productLensFixedHomEquiv V D E).symm_apply_apply g
  change modelMap V (productLensFixedHomEquiv V C D f) = f at hf
  change modelMap V (productLensFixedHomEquiv V D E g) = g at hg
  rw [← hf, ← hg, ← modelMap_comp, productLensFixedHomEquiv_modelMap]
  simp only [productLensFixedHomEquiv_modelMap]

/-- Forget a Boolean complement through the actual semantic arrow to the one-point complement. -/
def forgetBool (V : Type) : model V Bool ⟶ model V Unit :=
  modelMap V (fun _ => ())

/-- This actual semantic change identifies two distinct states at every retained view. -/
theorem forgetBool_not_injective (V : Type) [Nonempty V] :
    ¬ Function.Injective ((FixedModel.Hom.modelHom (forgetBool V)).hom.onSort .source) := by
  intro injective
  have same : (Classical.choice (inferInstance : Nonempty V), false) =
      (Classical.choice (inferInstance : Nonempty V), true) := injective rfl
  exact Bool.false_ne_true (congrArg Prod.snd same)

/-- Reading alone is preserved by the existing Boolean counterexample. -/
theorem readOnly_get (x : Bool × Bool) :
    (Lens.product Bool Bool).get (Lens.BooleanExample.readOnlyState x) =
      (Lens.product Bool Bool).get x := Lens.BooleanExample.readOnly_get x

/-- The reading-preserving state function still fails the actual update square. -/
theorem readOnly_put_fails :
    Lens.BooleanExample.readOnlyState ((Lens.product Bool Bool).put (false, false) true) ≠
      (Lens.product Bool Bool).put (Lens.BooleanExample.readOnlyState (false, false)) true :=
  Lens.BooleanExample.readOnly_put_fails

/-- The get-only Boolean function is absent from the entire actual fixed-model hom set. -/
theorem readOnly_no_fixed_hom : ¬ ∃ f : model Bool Bool ⟶ model Bool Bool,
    (FixedModel.Hom.modelHom f).hom.onSort .source = Lens.BooleanExample.readOnlyState := by
  rintro ⟨f, state⟩
  let e := Lens.Fixed.modelHomEquiv (fixedObject Bool Bool) (fixedObject Bool Bool)
  let raw := e.symm f
  have recovered := e.apply_symm_apply f
  have rawState : raw.val.state = Lens.BooleanExample.readOnlyState := by
    funext x
    have h := congrArg (fun k : model Bool Bool ⟶ model Bool Bool =>
      (FixedModel.Hom.modelHom k).hom.onSort .source x) recovered
    change raw.val.state x = _ at h
    exact h.trans (congrFun state x)
  exact Lens.BooleanExample.readOnly_no_hom
    ⟨raw.val, rawState, funext (fixed_view Bool raw)⟩

end SHIGURE.SemanticChanges.CompletionExamples.ProductLens
