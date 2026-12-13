import Formal.SHIGURE.Part3.QuotientsSymmetry.PartialTotalization
import Formal.SHIGURE.Part3.QuotientsSymmetry.SplittingIdempotents

/-! # Actual image splittings of exact-domain partial systems

Theorem 9.21 retains all semantic comparisons and the specified requirements.

## Implementation notes

The inverse uses the actual image of the partial idempotent and retains its
source system. Its unit and counit are identity maps on the source, while the
image coordinate maps compute the target comparisons. The concrete image is
used instead of an abstract chosen quasi-inverse so that its carrier, domains
and maps have the formulas of Theorem 9.21. For fixed source and
requirements, full subcategories retain all the commuting comparisons already
present in the splitting and idempotent categories. Source equality transports
the requested pairs without introducing a second copy of the state carrier.
A separate category carrying duplicate source-equality and requirement records
would reproduce the existing full-subcategory construction; restricting source
maps to identities would instead describe its strict fiber.
-/

universe u

namespace SHIGURE.QuotientsSymmetry

open CategoryTheory

variable {E O : Type u}

namespace CommutingIdempotent

/-- Theorem 9.21: every point of the actual image is fixed by the idempotent. -/
theorem partial_image_fixed (N : CommutingIdempotent (PartialUnarySystem E O))
    (x : Set.range N.map.toFun) : N.map.toFun x.val = x.val := by
  rcases x.property with ⟨y, hy⟩
  rw [← hy]
  exact congrArg (fun f : N.source ⟶ N.source => f.toFun y) N.idempotent

/-- Theorem 9.21: defined operations on image points remain in the image. -/
theorem partial_image_operation_mem (N : CommutingIdempotent (PartialUnarySystem E O))
    (e : E) (x : Set.range N.map.toFun) (hx : (N.source.operation e x.val).Dom) :
    (N.source.operation e x.val).get hx ∈ Set.range N.map.toFun := by
  refine ⟨(N.source.operation e x.val).get hx, ?_⟩
  exact (N.map.operation_comm e x.val hx).trans
    (Part.get_eq_get_of_eq _ _ (congrArg (N.source.operation e) (N.partial_image_fixed x)))

/-- Theorem 9.21's actual image, with domain the intersection of the old domain and image. -/
def partialImageSystem (N : CommutingIdempotent (PartialUnarySystem E O)) :
    PartialUnarySystem E O where
  State := Set.range N.map.toFun
  operation e x :=
    { Dom := (N.source.operation e x.val).Dom
      get := fun hx => ⟨(N.source.operation e x.val).get hx,
        N.partial_image_operation_mem e x hx⟩ }
  observe x := N.source.observe x.val

/-- The image domain is exactly `D_e ∩ Q_N`, read on an image subtype point. -/
theorem partialImageSystem_domain (N : CommutingIdempotent (PartialUnarySystem E O))
    (e : E) (x : N.partialImageSystem.State) :
    (N.partialImageSystem.operation e x).Dom ↔ (N.source.operation e x.val).Dom := Iff.rfl

/-- On its exact domain, the image operation has the original operation value. -/
@[simp] theorem partialImageSystem_value (N : CommutingIdempotent (PartialUnarySystem E O))
    (e : E) (x : N.partialImageSystem.State) (hx : (N.partialImageSystem.operation e x).Dom) :
    ((N.partialImageSystem.operation e x).get hx).val = (N.source.operation e x.val).get hx := rfl

/-- Theorem 9.21's projection is the idempotent with codomain restricted to its actual range. -/
def partialImageProjection (N : CommutingIdempotent (PartialUnarySystem E O)) :
    N.source ⟶ N.partialImageSystem where
  toFun x := ⟨N.map.toFun x, ⟨x, rfl⟩⟩
  domain_iff := N.map.domain_iff
  operation_comm e x hx := Subtype.ext (N.map.operation_comm e x hx)
  observe_comm := N.map.observe_comm

/-- Forgetting the image witness gives the original idempotent value. -/
@[simp] theorem partialImageProjection_toFun (N : CommutingIdempotent (PartialUnarySystem E O))
    (x : N.source.State) : (N.partialImageProjection.toFun x).val = N.map.toFun x := rfl

/-- The codomain-restricted idempotent reaches every point of the image. -/
theorem partialImageProjection_surjective (N : CommutingIdempotent (PartialUnarySystem E O)) :
    Function.Surjective N.partialImageProjection.toFun := by
  intro x
  obtain ⟨y, hy⟩ := x.property
  exact ⟨y, Subtype.ext hy⟩

/-- Inclusion of the image preserves and reflects the restricted domains. -/
def partialImageInclusion (N : CommutingIdempotent (PartialUnarySystem E O)) :
    N.partialImageSystem ⟶ N.source where
  toFun := Subtype.val
  domain_iff _ _ := Iff.rfl
  operation_comm _ _ _ := rfl
  observe_comm _ := rfl

/-- This simplification for Theorem 9.21 reduces evaluation of the image section to the underlying
state fixed by the idempotent. -/
@[simp] theorem partialImageInclusion_toFun (N : CommutingIdempotent (PartialUnarySystem E O))
    (x : N.partialImageSystem.State) : N.partialImageInclusion.toFun x = x.val := rfl

/-- Theorem 9.21: idempotence supplies the image section equation. -/
theorem partial_image_section_q (N : CommutingIdempotent (PartialUnarySystem E O)) :
    N.partialImageInclusion ≫ N.partialImageProjection = 𝟙 N.partialImageSystem := by
  apply PartialUnarySystem.Hom.ext
  funext x
  apply Subtype.ext
  exact N.partial_image_fixed x

/-- The explicit inverse image splitting in the exact-domain partial category. -/
def partialImageSplitting (N : CommutingIdempotent (PartialUnarySystem E O)) :
    Splitting (PartialUnarySystem E O) where
  source := N.source
  target := N.partialImageSystem
  q := N.partialImageProjection
  s := N.partialImageInclusion
  section_q := N.partial_image_section_q

/-- The image splitting recovers the given semantic endomorphism. -/
theorem partial_image_composite (N : CommutingIdempotent (PartialUnarySystem E O)) :
    N.partialImageProjection ≫ N.partialImageInclusion = N.map := by
  apply PartialUnarySystem.Hom.ext
  rfl

/-- Commutation makes the actual comparison function carry one image into the other. -/
theorem partial_image_map_mem {N N' : CommutingIdempotent (PartialUnarySystem E O)}
    (f : N ⟶ N') (x : N.partialImageSystem.State) :
    f.map.toFun x.val ∈ Set.range N'.map.toFun := by
  rcases x.property with ⟨y, hy⟩
  refine ⟨f.map.toFun y, ?_⟩
  have hf := congrArg (fun k : N.source ⟶ N'.source => k.toFun y) f.comm
  change f.map.toFun (N.map.toFun y) = N'.map.toFun (f.map.toFun y) at hf
  rw [← hf, hy]

/-- Theorem 9.21's comparison on image quotients is restriction of the ambient map. -/
def partialImageMap {N N' : CommutingIdempotent (PartialUnarySystem E O)} (f : N ⟶ N') :
    N.partialImageSystem ⟶ N'.partialImageSystem where
  toFun x := ⟨f.map.toFun x.val, partial_image_map_mem f x⟩
  domain_iff e x := f.map.domain_iff e x.val
  operation_comm e x hx := Subtype.ext (f.map.operation_comm e x.val hx)
  observe_comm x := f.map.observe_comm x.val

/-- Restricted image comparisons satisfy both source and quotient comparison squares. -/
theorem partialImageMap_squares
    {N N' : CommutingIdempotent (PartialUnarySystem E O)} (f : N ⟶ N') :
    N.partialImageProjection ≫ partialImageMap f = f.map ≫ N'.partialImageProjection ∧
      N.partialImageInclusion ≫ f.map = partialImageMap f ≫ N'.partialImageInclusion := by
  constructor
  · apply PartialUnarySystem.Hom.ext
    funext x
    apply Subtype.ext
    exact congrArg (fun k : N.source ⟶ N'.source => k.toFun x) f.comm
  · apply PartialUnarySystem.Hom.ext
    rfl

/-- A commuting comparison restricts to a comparison of its two actual image splittings. -/
def partialImageComparison {N N' : CommutingIdempotent (PartialUnarySystem E O)} (f : N ⟶ N') :
    N.partialImageSplitting ⟶ N'.partialImageSplitting where
  sourceMap := f.map
  targetMap := partialImageMap f
  quotient_comm := (partialImageMap_squares f).1
  section_comm := (partialImageMap_squares f).2

end CommutingIdempotent

/-- Theorem 9.21's inverse functor restricts every commuting state comparison to actual images. -/
def partialIdempotentToSplitting :
    CommutingIdempotent (PartialUnarySystem E O) ⥤ Splitting (PartialUnarySystem E O) where
  obj N := N.partialImageSplitting
  map f := CommutingIdempotent.partialImageComparison f
  map_id _ := by apply Splitting.Hom.ext <;> rfl
  map_comp _ _ := by apply Splitting.Hom.ext <;> rfl

/-- On original states the inverse functor retains the given comparison. -/
@[simp] theorem partialIdempotentToSplitting_map_sourceMap
    {N N' : CommutingIdempotent (PartialUnarySystem E O)} (f : N ⟶ N') :
    (partialIdempotentToSplitting.map f).sourceMap = f.map := rfl

/-- On image points the inverse functor evaluates the underlying comparison. -/
@[simp] theorem partialIdempotentToSplitting_map_targetMap_toFun
    {N N' : CommutingIdempotent (PartialUnarySystem E O)} (f : N ⟶ N')
    (x : Set.range N.map.toFun) :
    ((partialIdempotentToSplitting.map f).targetMap.toFun x).val = f.map.toFun x.val := rfl

/-- Theorem 9.21: the given section sends each quotient state to its unique representative used by the image comparison. -/
private theorem partial_section_apply (Z : Splitting (PartialUnarySystem E O)) (y : Z.target.State) :
    Z.q.toFun (Z.s.toFun y) = y :=
  congrArg (fun k : Z.target ⟶ Z.target => k.toFun y) Z.section_q

/-- The unit component sends a quotient state to its specified representative in the image. -/
private def partialImageUnitComponent (Z : Splitting (PartialUnarySystem E O)) :
    Z ≅ ((splittingToIdempotent _).obj Z).partialImageSplitting where
  hom :=
    { sourceMap := 𝟙 Z.source
      targetMap :=
        { toFun := fun y => ⟨Z.s.toFun y, ⟨Z.s.toFun y,
            congrArg Z.s.toFun (partial_section_apply Z y)⟩⟩
          domain_iff := Z.s.domain_iff
          operation_comm := fun e y hy => Subtype.ext (Z.s.operation_comm e y hy)
          observe_comm := Z.s.observe_comm }
      quotient_comm := by apply PartialUnarySystem.Hom.ext; rfl
      section_comm := by apply PartialUnarySystem.Hom.ext; rfl }
  inv :=
    { sourceMap := 𝟙 Z.source
      targetMap := ((splittingToIdempotent _).obj Z).partialImageInclusion ≫ Z.q
      quotient_comm := by
        apply PartialUnarySystem.Hom.ext
        funext x
        exact partial_section_apply Z (Z.q.toFun x)
      section_comm := by
        apply PartialUnarySystem.Hom.ext
        funext x
        exact (((splittingToIdempotent _).obj Z).partial_image_fixed x).symm }
  hom_inv_id := by
    apply Splitting.Hom.ext
    · rfl
    · apply PartialUnarySystem.Hom.ext
      funext y
      exact partial_section_apply Z y
  inv_hom_id := by
    apply Splitting.Hom.ext
    · rfl
    · apply PartialUnarySystem.Hom.ext
      funext x
      apply Subtype.ext
      exact ((splittingToIdempotent _).obj Z).partial_image_fixed x

/-- Theorem 9.21's splitting round trip is natural with respect to all comparisons. -/
def partialSplittingImageUnitIso : 𝟭 (Splitting (PartialUnarySystem E O)) ≅
    splittingToIdempotent (PartialUnarySystem E O) ⋙ partialIdempotentToSplitting :=
  NatIso.ofComponents partialImageUnitComponent (fun {Z Z'} f => by
    apply Splitting.Hom.ext
    · rfl
    · apply PartialUnarySystem.Hom.ext
      funext y
      apply Subtype.ext
      exact congrArg (fun k : Z.target ⟶ Z'.source => k.toFun y) f.section_comm.symm)

/-- The unit comparison is identity on original states. -/
@[simp] theorem partialSplittingImageUnitIso_sourceMap (Z : Splitting (PartialUnarySystem E O)) :
    (partialSplittingImageUnitIso.hom.app Z).sourceMap = 𝟙 Z.source := rfl

/-- The unit identifies the quotient with the image by sending a state to its section value. -/
@[simp] theorem partialSplittingImageUnitIso_targetMap_toFun
    (Z : Splitting (PartialUnarySystem E O)) (y : Z.target.State) :
    ((partialSplittingImageUnitIso.hom.app Z).targetMap.toFun y).val = Z.s.toFun y := rfl

/-- The inverse unit applies the original quotient map to the underlying image point. -/
@[simp] theorem partialSplittingImageUnitIso_inv_targetMap_toFun
    (Z : Splitting (PartialUnarySystem E O)) (x : Set.range (Z.q ≫ Z.s).toFun) :
    (partialSplittingImageUnitIso.inv.app Z).targetMap.toFun x = Z.q.toFun x.val := rfl

/-- Projection followed by inclusion recovers the original idempotent naturally. -/
def partialSplittingImageCounitIso :
    partialIdempotentToSplitting ⋙ splittingToIdempotent (PartialUnarySystem E O) ≅
      𝟭 (CommutingIdempotent (PartialUnarySystem E O)) :=
  NatIso.ofComponents (fun N => Iso.refl N) (fun f => by
    apply CommutingIdempotent.Hom.ext
    apply PartialUnarySystem.Hom.ext
    rfl)

/-- On original states the counit is the identity comparison. -/
@[simp] theorem partialSplittingImageCounitIso_map (N : CommutingIdempotent (PartialUnarySystem E O)) :
    (partialSplittingImageCounitIso.hom.app N).map = 𝟙 N.source := rfl

/-- Theorem 9.21's entire splitting/idempotent category equivalence, with the actual image inverse. -/
noncomputable def partialSplittingIdempotentEquivalence :
    Splitting (PartialUnarySystem E O) ≌ CommutingIdempotent (PartialUnarySystem E O) where
  functor := splittingToIdempotent _
  inverse := partialIdempotentToSplitting
  unitIso := partialSplittingImageUnitIso
  counitIso := partialSplittingImageCounitIso
  functor_unitIso_comp _ := by
    apply CommutingIdempotent.Hom.ext
    apply PartialUnarySystem.Hom.ext
    rfl

/-- Theorem 9.21: actual image splittings prove equivalence without external certificates. -/
theorem partialSplittingToIdempotent_isEquivalence :
    (splittingToIdempotent (PartialUnarySystem E O)).IsEquivalence :=
  (partialSplittingIdempotentEquivalence (E := E) (O := O)).isEquivalence_functor

/-- The inverse equivalence uses the displayed actual-image splitting. -/
theorem partialSplittingIdempotentEquivalence_inverse_iso
    (N : CommutingIdempotent (PartialUnarySystem E O)) :
    Nonempty (partialSplittingIdempotentEquivalence.inverse.obj N ≅ N.partialImageSplitting) :=
  ⟨Iso.refl _⟩

/-- Theorem 9.21: the quotient and the split composite identify precisely the same pairs. -/
theorem partial_splitting_kernel_eq (Z : Splitting (PartialUnarySystem E O)) :
    Setoid.ker (Z.q ≫ Z.s).toFun = Setoid.ker Z.q.toFun := by
  apply Setoid.ext
  intro x y
  change Z.s.toFun (Z.q.toFun x) = Z.s.toFun (Z.q.toFun y) ↔
    Z.q.toFun x = Z.q.toFun y
  constructor
  · intro h
    simpa only [partial_section_apply] using congrArg Z.q.toFun h
  · exact congrArg Z.s.toFun

/-- Theorem 9.21's primitive identification requirements correspond exactly under the equivalence. -/
theorem partial_splitting_requirement_iff (Z : Splitting (PartialUnarySystem E O))
    (R : Z.source.State → Z.source.State → Prop) :
    (∀ x y, R x y → Z.q.toFun x = Z.q.toFun y) ↔
      ∀ x y, R x y → (Z.q ≫ Z.s).toFun x = (Z.q ≫ Z.s).toFun y := by
  change (∀ x y, R x y → (Setoid.ker Z.q.toFun).r x y) ↔
    ∀ x y, R x y → (Setoid.ker (Z.q ≫ Z.s).toFun).r x y
  rw [partial_splitting_kernel_eq]

/-- Theorem 9.21 fixed-requirement API: splittings whose source equals `A` and whose quotient
identifies every pair in `R`. The source equality transports states before testing the kernel. -/
def partialRequiredSplittingProperty (A : PartialUnarySystem E O) (R : A.State → A.State → Prop) :
    ObjectProperty (Splitting (PartialUnarySystem E O)) := fun Z =>
  ∃ h : Z.source = A, ∀ x y, R x y →
    ((eqToHom h.symm : A ⟶ Z.source) ≫ Z.q).toFun x =
      ((eqToHom h.symm : A ⟶ Z.source) ≫ Z.q).toFun y

/-- Theorem 9.21 fixed-requirement API: idempotents whose source equals `A` and which identify
every pair in `R`, after transporting states along that source equality. -/
def partialRequiredIdempotentProperty (A : PartialUnarySystem E O) (R : A.State → A.State → Prop) :
    ObjectProperty (CommutingIdempotent (PartialUnarySystem E O)) := fun N =>
  ∃ h : N.source = A, ∀ x y, R x y →
    ((eqToHom h.symm : A ⟶ N.source) ≫ N.map).toFun x =
      ((eqToHom h.symm : A ⟶ N.source) ≫ N.map).toFun y

/-- Theorem 9.21 with fixed source and requirements. The forward functor takes the split
composite, and its inverse takes actual images on this pair of full subcategories. -/
def partialRequiredSplittingIdempotentEquivalence (A : PartialUnarySystem E O)
    (R : A.State → A.State → Prop) :
    (partialRequiredSplittingProperty A R).FullSubcategory ≌
      (partialRequiredIdempotentProperty A R).FullSubcategory where
  functor := (partialRequiredIdempotentProperty A R).lift
    ((partialRequiredSplittingProperty A R).ι ⋙ splittingToIdempotent _) (fun Z => by
      obtain ⟨hsource, hR⟩ := Z.property
      exact ⟨hsource, fun x y hxy => congrArg Z.obj.s.toFun (hR x y hxy)⟩)
  inverse := (partialRequiredSplittingProperty A R).lift
    ((partialRequiredIdempotentProperty A R).ι ⋙ partialIdempotentToSplitting) (fun N => by
      obtain ⟨hsource, hR⟩ := N.property
      exact ⟨hsource, fun x y hxy => Subtype.ext (hR x y hxy)⟩)
  unitIso := NatIso.ofComponents
    (fun Z => (partialRequiredSplittingProperty A R).isoMk (partialSplittingImageUnitIso.app Z.obj))
    (fun f => ObjectProperty.hom_ext _ (partialSplittingImageUnitIso.hom.naturality f.hom))
  counitIso := NatIso.ofComponents
    (fun N => (partialRequiredIdempotentProperty A R).isoMk (partialSplittingImageCounitIso.app N.obj))
    (fun f => ObjectProperty.hom_ext _ (partialSplittingImageCounitIso.hom.naturality f.hom))
  functor_unitIso_comp _ := by
    apply ObjectProperty.hom_ext
    apply CommutingIdempotent.Hom.ext
    apply PartialUnarySystem.Hom.ext
    rfl

end SHIGURE.QuotientsSymmetry
