import Formal.SHIGURE.Part3.SemanticChanges.CompletionExamples.ProductLensFixedMaps
import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory

/-! # Every comparison of actual product-lens changes

Example 7.12 recovers all comparisons in the original change groupoid
`Core (Arrow (Lens.Fixed.Semantic V))`. Fully faithful recovery of the actual
fixed-model maps also recovers all endpoint isomorphisms. The whole arrow
isomorphism is reconstructed with `Arrow.isoMk`; its square is exactly
`b (r c) = r' (a c)` for the two complement bijections.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.CompletionExamples.ProductLens

open CategoryTheory

/-- Encode every complement type and function in the original fixed-model category. -/
def productLensFunctor (V : Type u) : Type u ⥤ Lens.Fixed.Semantic V where
  obj := model V
  map := modelMap V
  map_id C := modelMap_id V C
  map_comp f g := modelMap_comp V f g

/-- Every actual arrow between the independently supplied product-lens models is recovered. -/
def productLensFullyFaithful (V : Type u) [Nonempty V] :
    (productLensFunctor V).FullyFaithful where
  preimage {C D} := productLensFixedHomEquiv V C D
  map_preimage {C D} f := (productLensFixedHomEquiv V C D).symm_apply_apply f
  preimage_map {C D} r := (productLensFixedHomEquiv V C D).apply_symm_apply r

/-- All actual fixed-model endpoint isomorphisms are exactly complement bijections. -/
def endpointIsoEquiv (V : Type u) [Nonempty V] (C D : Type u) :
    (model V C ≅ model V D) ≃ (C ≃ D) :=
  ((productLensFullyFaithful V).isoEquiv (X := C) (Y := D)).symm.trans
    equivEquivIso.symm

/-- The recovered endpoint bijection reads the complement function of the whole original map. -/
@[simp] theorem endpointIsoEquiv_apply (V : Type u) [Nonempty V] {C D : Type u}
    (e : model V C ≅ model V D) :
    (endpointIsoEquiv V C D e : C → D) = productLensFixedHomEquiv V C D e.hom := rfl

/-- Every complement bijection produces the actual semantic endpoint map with that same function. -/
@[simp] theorem endpointIsoEquiv_symm_hom (V : Type u) [Nonempty V] {C D : Type u}
    (e : C ≃ D) : ((endpointIsoEquiv V C D).symm e).hom = modelMap V e := rfl

/-- The original Construction 7.4 change object of an arbitrary product-lens semantic map. -/
def change (V : Type u) {C D : Type u} (r : C → D) :
    ChangeGroupoid (Lens.Fixed.Semantic V) :=
  SHIGURE.SemanticChanges.change (Lens.Fixed.Semantic V) (modelMap V r)

/-- The original comparison data in Example 7.12: independent endpoint bijections and their square. -/
def ComparisonData {C C' D D' : Type u} (r : C → C') (r' : D → D') :=
  {ab : (C ≃ D) × (C' ≃ D') // ∀ c, ab.2 (r c) = r' (ab.1 c)}

/-- Every actual core-arrow comparison supplies the two full endpoint bijections and the original square. -/
def toComparisonData (V : Type u) [Nonempty V] {C C' D D' : Type u}
    (r : C → C') (r' : D → D') (e : change V r ⟶ change V r') : ComparisonData r r' :=
  ⟨(endpointIsoEquiv V C D (Comma.leftIso e.iso),
    endpointIsoEquiv V C' D' (Comma.rightIso e.iso)), fun c => by
    have square := congrArg (productLensFixedHomEquiv V C D') (Arrow.w e.iso.hom)
    change productLensFixedHomEquiv V C D' (e.iso.hom.left ≫ modelMap V r') =
      productLensFixedHomEquiv V C D' (modelMap V r ≫ e.iso.hom.right) at square
    rw [productLensFixedHomEquiv_comp, productLensFixedHomEquiv_comp,
      productLensFixedHomEquiv_modelMap, productLensFixedHomEquiv_modelMap] at square
    exact congrFun square.symm c⟩

/-- Reconstruct a whole original core-arrow comparison from any pair of complement bijections satisfying the square. -/
def ofComparisonData (V : Type u) [Nonempty V] {C C' D D' : Type u}
    (r : C → C') (r' : D → D') (d : ComparisonData r r') : change V r ⟶ change V r' :=
  ⟨Arrow.isoMk ((endpointIsoEquiv V C D).symm d.val.1)
    ((endpointIsoEquiv V C' D').symm d.val.2) (by
      change modelMap V (d.val.1 : C → D) ≫ modelMap V r' =
        modelMap V r ≫ modelMap V (d.val.2 : C' → D')
      rw [← modelMap_comp, ← modelMap_comp]
      exact congrArg (modelMap V) (funext fun c => (d.property c).symm))⟩

/-- Reconstructing and reading a comparison retains both complete bijections. -/
@[simp] theorem toComparisonData_ofComparisonData (V : Type u) [Nonempty V]
    {C C' D D' : Type u} (r : C → C') (r' : D → D') (d : ComparisonData r r') :
    toComparisonData V r r' (ofComparisonData V r r' d) = d := by
  apply Subtype.ext
  apply Prod.ext
  · change endpointIsoEquiv V C D ((endpointIsoEquiv V C D).symm d.val.1) = d.val.1
    exact (endpointIsoEquiv V C D).apply_symm_apply _
  · change endpointIsoEquiv V C' D' ((endpointIsoEquiv V C' D').symm d.val.2) = d.val.2
    exact (endpointIsoEquiv V C' D').apply_symm_apply _

/-- Reading and reconstructing any comparison recovers its whole original core-arrow morphism. -/
@[simp] theorem ofComparisonData_toComparisonData (V : Type u) [Nonempty V]
    {C C' D D' : Type u} (r : C → C') (r' : D → D') (e : change V r ⟶ change V r') :
    ofComparisonData V r r' (toComparisonData V r r' e) = e := by
  apply Core.hom_ext
  apply Arrow.hom_ext
  · exact congrArg Iso.hom
      ((endpointIsoEquiv V C D).symm_apply_apply (Comma.leftIso e.iso))
  · exact congrArg Iso.hom
      ((endpointIsoEquiv V C' D').symm_apply_apply (Comma.rightIso e.iso))

/-- Example 7.12: all comparisons of actual semantic changes correspond to all bijective complement squares. -/
def comparisonEquiv (V : Type u) [Nonempty V] {C C' D D' : Type u}
    (r : C → C') (r' : D → D') :
    (change V r ⟶ change V r') ≃ ComparisonData r r' where
  toFun := toComparisonData V r r'
  invFun := ofComparisonData V r r'
  left_inv := ofComparisonData_toComparisonData V r r'
  right_inv := toComparisonData_ofComparisonData V r r'

/-- The inverse correspondence retains the actual source endpoint map. -/
@[simp] theorem comparisonEquiv_symm_left (V : Type u) [Nonempty V]
    {C C' D D' : Type u} (r : C → C') (r' : D → D') (d : ComparisonData r r') :
    ((comparisonEquiv V r r').symm d).iso.hom.left = modelMap V d.val.1 := rfl

/-- The inverse correspondence retains the actual target endpoint map. -/
@[simp] theorem comparisonEquiv_symm_right (V : Type u) [Nonempty V]
    {C C' D D' : Type u} (r : C → C') (r' : D → D') (d : ComparisonData r r') :
    ((comparisonEquiv V r r').symm d).iso.hom.right = modelMap V d.val.2 := rfl

/-- All original states of the source endpoint are mapped by the recovered first bijection. -/
theorem comparisonEquiv_left_state (V : Type u) [Nonempty V]
    {C C' D D' : Type u} (r : C → C') (r' : D → D') (e : change V r ⟶ change V r')
    (v : V) (c : C) :
    (FixedModel.Hom.modelHom e.iso.hom.left).hom.onSort .source (v, c) =
      (v, (comparisonEquiv V r r' e).val.1 c) := hom_state V e.iso.hom.left (v, c)

/-- All original states of the target endpoint are mapped by the recovered second bijection. -/
theorem comparisonEquiv_right_state (V : Type u) [Nonempty V]
    {C C' D D' : Type u} (r : C → C') (r' : D → D') (e : change V r ⟶ change V r')
    (v : V) (c : C') :
    (FixedModel.Hom.modelHom e.iso.hom.right).hom.onSort .source (v, c) =
      (v, (comparisonEquiv V r r' e).val.2 c) := hom_state V e.iso.hom.right (v, c)

/-- The identity comparison has the two identity complement bijections. -/
def ComparisonData.identity {C D : Type u} (r : C → D) : ComparisonData r r :=
  ⟨(Equiv.refl C, Equiv.refl D), fun _ => rfl⟩

/-- Comparison squares compose by the two original endpoint bijections. -/
def ComparisonData.comp {C C' D D' E E' : Type u}
    {r : C → C'} {r' : D → D'} {r'' : E → E'}
    (d : ComparisonData r r') (e : ComparisonData r' r'') : ComparisonData r r'' :=
  ⟨(d.val.1.trans e.val.1, d.val.2.trans e.val.2), fun c =>
    (congrArg e.val.2 (d.property c)).trans (e.property (d.val.1 c))⟩

/-- Recovering the actual identity comparison yields the identity pair, with its entire square. -/
@[simp] theorem comparisonEquiv_id (V : Type u) [Nonempty V] {C D : Type u} (r : C → D) :
    comparisonEquiv V r r (𝟙 (change V r)) = ComparisonData.identity r := by
  apply Subtype.ext
  apply Prod.ext
  · apply Equiv.ext
    intro c
    change productLensFixedHomEquiv V C C (𝟙 (model V C)) c = c
    rw [productLensFixedHomEquiv_id]
    rfl
  · apply Equiv.ext
    intro d
    change productLensFixedHomEquiv V D D (𝟙 (model V D)) d = d
    rw [productLensFixedHomEquiv_id]
    rfl

/-- Recovering any actual composite comparison gives composition of the complete bijective pairs. -/
theorem comparisonEquiv_comp (V : Type u) [Nonempty V] {C C' D D' E E' : Type u}
    (r : C → C') (r' : D → D') (r'' : E → E')
    (f : change V r ⟶ change V r') (g : change V r' ⟶ change V r'') :
    comparisonEquiv V r r'' (f ≫ g) =
      (comparisonEquiv V r r' f).comp (comparisonEquiv V r' r'' g) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Equiv.ext
    intro c
    change productLensFixedHomEquiv V C E (f.iso.hom.left ≫ g.iso.hom.left) c =
      productLensFixedHomEquiv V D E g.iso.hom.left
        (productLensFixedHomEquiv V C D f.iso.hom.left c)
    rw [productLensFixedHomEquiv_comp]
    rfl
  · apply Equiv.ext
    intro c
    change productLensFixedHomEquiv V C' E' (f.iso.hom.right ≫ g.iso.hom.right) c =
      productLensFixedHomEquiv V D' E' g.iso.hom.right
        (productLensFixedHomEquiv V C' D' f.iso.hom.right c)
    rw [productLensFixedHomEquiv_comp]
    rfl

/-- The original two-element complement admits its explicit involutive flip. -/
def complementFlip : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

/-- The Boolean forgetting change has a genuine comparison that flips its source complement. -/
def forgetFlipData : ComparisonData (fun _ : Bool => ()) (fun _ : Bool => ()) :=
  ⟨(complementFlip, Equiv.refl Unit), fun _ => rfl⟩

/-- The nonidentity bijective pair acts in the actual original change groupoid. -/
def forgetFlipComparison :
    change Bool (fun _ : Bool => ()) ⟶ change Bool (fun _ : Bool => ()) :=
  (comparisonEquiv Bool _ _).symm forgetFlipData

/-- The actual source endpoint comparison flips every Boolean complement and fixes its view. -/
theorem forgetFlipComparison_state (v c : Bool) :
    (FixedModel.Hom.modelHom forgetFlipComparison.iso.hom.left).hom.onSort .source (v, c) =
      (v, !c) := rfl

/-- This actual comparison is distinct from the identity comparison. -/
theorem forgetFlipComparison_ne_identity :
    forgetFlipComparison ≠ 𝟙 (change Bool (fun _ : Bool => ())) := by
  intro h
  have value := congrArg (fun e : change Bool (fun _ : Bool => ()) ⟶
      change Bool (fun _ : Bool => ()) =>
    (FixedModel.Hom.modelHom e.iso.hom.left).hom.onSort .source (false, false)) h
  change (false, true) = (false, false) at value
  exact Bool.false_ne_true (congrArg Prod.snd value).symm

/-- The actual noninjective forgetting map is not an isomorphism of fixed models. -/
theorem forgetBool_not_isIso (V : Type) [Nonempty V] : ¬ IsIso (forgetBool V) := by
  intro h
  letI := h
  let e : Bool ≃ Unit := endpointIsoEquiv V Bool Unit (asIso (forgetBool V))
  exact Bool.false_ne_true (e.injective (Subsingleton.elim _ _))

/-- The identity Boolean change and the forgetting change have no comparison in the actual change groupoid. -/
theorem identity_not_comparable_to_forgetting :
    ¬ Nonempty (change Bool (id : Bool → Bool) ⟶ change Bool (fun _ : Bool => ())) := by
  rintro ⟨e⟩
  let b : Bool ≃ Unit := (comparisonEquiv Bool _ _ e).val.2
  exact Bool.false_ne_true (b.injective (Subsingleton.elim _ _))

end SHIGURE.SemanticChanges.CompletionExamples.ProductLens
