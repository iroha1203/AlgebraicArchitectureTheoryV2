import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveEndpointFiberBase

/-! # Strict Hom classification of the specified primitive endpoint fiber

Every comparison in the actual two-fiber fixes the transported model arrow.
Conversely, equality of transported arrows gives its unique comparison, with
both endpoint isomorphisms recovered from the specified identifications.
-/

universe u

namespace SHIGURE.SemanticChanges

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges

variable {S T : Theory.{u}} {u : Interpretation S T} {A : Model S} {B : Model T}

/-- Given endpoint isomorphisms, convert equality of transported arrows into the comparison square
needed for fiber recovery in Theorem 7.6. -/
private theorem transported_square_iff
    {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {x y a : C} {x' y' b : D} (α : x ≅ a) (β : y ≅ a)
    (α' : x' ≅ b) (β' : y' ≅ b) (h : x ⟶ F.obj x') (k : y ⟶ F.obj y') :
    α.inv ≫ h ≫ F.map α'.hom = β.inv ≫ k ≫ F.map β'.hom ↔
      (α ≪≫ β.symm).hom ≫ k = h ≫ F.map (α' ≪≫ β'.symm).hom := by
  constructor
  · intro same
    have transported := congrArg (fun q => α.hom ≫ q ≫ F.map β'.inv) same
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, ← F.map_comp, Iso.hom_inv_id,
      F.map_id, Category.comp_id] using transported.symm
  · intro square
    simp only [Iso.trans_hom, Iso.symm_hom] at square
    rw [F.map_comp] at square
    have transported := congrArg (fun q => α.inv ≫ q ≫ F.map β'.hom) square
    simpa only [Category.assoc,
      Iso.inv_hom_id_assoc, ← F.map_comp, Iso.inv_hom_id,
      F.map_id, Category.comp_id] using transported.symm

/-- A fiber arrow's entire source isomorphism is forced by the specified source identifications. -/
theorem primitiveFiberHom_source {X Y : PrimitiveEndpointFiber u A B} (f : X ⟶ Y) :
    (PrimitiveComparison.ofHom f.fst).sourceIso =
      primitiveSourceIdentification X ≪≫ (primitiveSourceIdentification Y).symm := by
  have h := congrArg (fun q => q.1.iso.hom)
    (endpointFiber_hom_condition (primitiveEndpoints u) (Core.mk A, Core.mk B) f)
  apply Iso.ext
  apply (cancel_mono (primitiveSourceIdentification Y).hom).1
  change (Comma.leftIso f.fst.hom.iso).hom ≫ (primitiveSourceIdentification Y).hom = _
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] using h

/-- A fiber arrow's entire target isomorphism is forced by the specified target identifications. -/
theorem primitiveFiberHom_target {X Y : PrimitiveEndpointFiber u A B} (f : X ⟶ Y) :
    (PrimitiveComparison.ofHom f.fst).targetIso =
      primitiveTargetIdentification X ≪≫ (primitiveTargetIdentification Y).symm := by
  have h := congrArg (fun q => q.2.iso.hom)
    (endpointFiber_hom_condition (primitiveEndpoints u) (Core.mk A, Core.mk B) f)
  apply Iso.ext
  apply (cancel_mono (primitiveTargetIdentification Y).hom).1
  change (Comma.rightIso f.fst.hom.iso).hom ≫ (primitiveTargetIdentification Y).hom = _
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] using h

/-- Every actual fiber comparison preserves the strict model arrow. -/
theorem strictPrimitiveHom_invariant {X Y : PrimitiveEndpointFiber u A B} (f : X ⟶ Y) :
    strictPrimitiveHom X = strictPrimitiveHom Y := by
  apply (transported_square_iff u.pullback
    (primitiveSourceIdentification X) (primitiveSourceIdentification Y)
    (primitiveTargetIdentification X) (primitiveTargetIdentification Y)
    X.fst.comparison.toModelHom Y.fst.comparison.toModelHom).2
  have square := (PrimitiveComparison.comm_iff _ _).1
    (PrimitiveComparison.ofHom f.fst).comm
  rw [primitiveFiberHom_source f, primitiveFiberHom_target f] at square
  exact square

/-- Equality of the readout reconstructs the raw comparison with exactly the forced endpoint data. -/
noncomputable def primitiveComparisonOfStrictEq
    {X Y : PrimitiveEndpointFiber u A B} (same : strictPrimitiveHom X = strictPrimitiveHom Y) :
    PrimitiveComparison X.fst Y.fst where
  sourceIso := primitiveSourceIdentification X ≪≫ (primitiveSourceIdentification Y).symm
  targetIso := primitiveTargetIdentification X ≪≫ (primitiveTargetIdentification Y).symm
  comm := (PrimitiveComparison.comm_iff _ _).2
    ((transported_square_iff u.pullback
      (primitiveSourceIdentification X) (primitiveSourceIdentification Y)
      (primitiveTargetIdentification X) (primitiveTargetIdentification Y)
      X.fst.comparison.toModelHom Y.fst.comparison.toModelHom).1 same)

/-- The reconstructed raw square is a morphism of the actual specified-endpoint fiber. -/
noncomputable def primitiveFiberHomOfStrictEq
    {X Y : PrimitiveEndpointFiber u A B} (same : strictPrimitiveHom X = strictPrimitiveHom Y) :
    X ⟶ Y :=
  endpointFiberHom (primitiveEndpoints u) (Core.mk A, Core.mk B)
    (primitiveComparisonOfStrictEq same).toHom (by
      apply Prod.ext
      · apply Core.hom_ext
        change ((primitiveSourceIdentification X) ≪≫
          (primitiveSourceIdentification Y).symm).hom ≫
          (primitiveSourceIdentification Y).hom = (primitiveSourceIdentification X).hom
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      · apply Core.hom_ext
        change ((primitiveTargetIdentification X) ≪≫
          (primitiveTargetIdentification Y).symm).hom ≫
          (primitiveTargetIdentification Y).hom = (primitiveTargetIdentification X).hom
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
          Iso.inv_hom_id, Category.comp_id])

/-- All fiber comparisons, including their complete raw square, are recovered uniquely. -/
theorem primitiveFiberHom_unique {X Y : PrimitiveEndpointFiber u A B} (f g : X ⟶ Y) :
    f = g := by
  apply CategoricalPullback.hom_ext
  · apply PrimitiveComparison.homEquiv.symm.injective
    apply PrimitiveComparison.ext
    · exact (primitiveFiberHom_source f).trans (primitiveFiberHom_source g).symm
    · exact (primitiveFiberHom_target f).trans (primitiveFiberHom_target g).symm
  · exact Subsingleton.elim _ _

/-- Reconstructing from the invariant of a given arrow returns that complete fiber arrow. -/
theorem primitiveFiberHom_recovery {X Y : PrimitiveEndpointFiber u A B} (f : X ⟶ Y) :
    primitiveFiberHomOfStrictEq (strictPrimitiveHom_invariant f) = f :=
  primitiveFiberHom_unique _ f

/-- Reading the reconstructed fiber arrow recovers the constructed raw endpoint square. -/
@[simp] theorem primitiveFiberHomOfStrictEq_comparison
    {X Y : PrimitiveEndpointFiber u A B} (same : strictPrimitiveHom X = strictPrimitiveHom Y) :
    PrimitiveComparison.ofHom (primitiveFiberHomOfStrictEq same).fst =
      primitiveComparisonOfStrictEq same :=
  PrimitiveComparison.ofHom_toHom _

/-- The actual Hom type is equivalent to equality of strict arrows. -/
noncomputable def primitiveFiberHomEquiv
    (X Y : PrimitiveEndpointFiber u A B) :
    (X ⟶ Y) ≃ (strictPrimitiveHom X = strictPrimitiveHom Y) where
  toFun := strictPrimitiveHom_invariant
  invFun := primitiveFiberHomOfStrictEq
  left_inv f := primitiveFiberHom_unique _ f
  right_inv _ := Subsingleton.elim _ _

/-- Insert an arbitrary strict model arrow, retaining identity endpoint identifications. -/
noncomputable def primitiveStrictObject (u : Interpretation S T) (A : Model S) (B : Model T)
    (h : A ⟶ u.pullback.obj B) : PrimitiveEndpointFiber u A B :=
  endpointFiberObj (primitiveEndpoints u) (Core.mk A, Core.mk B)
    ⟨A, B, PrimitiveModelMap.ofModelHom h⟩ (Iso.refl _)

/-- The strict inverse object reads back the complete supplied model arrow. -/
@[simp] theorem strictPrimitiveHom_strictObject (h : A ⟶ u.pullback.obj B) :
    strictPrimitiveHom (primitiveStrictObject u A B h) = h := by
  change (𝟙 A) ≫ (PrimitiveModelMap.ofModelHom h).toModelHom ≫
    u.pullback.map (𝟙 B) = h
  simp only [PrimitiveModelMap.toModelHom_ofModelHom, Functor.map_id,
    Category.id_comp, Category.comp_id]

/-- The forward functor reads the transported original primitive carrier maps. -/
noncomputable def primitiveEndpointReadout (u : Interpretation S T) (A : Model S) (B : Model T) :
    PrimitiveEndpointFiber u A B ⥤ Discrete (A ⟶ u.pullback.obj B) where
  obj X := Discrete.mk (strictPrimitiveHom X)
  map f := Discrete.eqToHom (strictPrimitiveHom_invariant f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The inverse functor inserts every strict model arrow as raw primitive functions. -/
noncomputable def primitiveEndpointStrictInverse
    (u : Interpretation S T) (A : Model S) (B : Model T) :
    Discrete (A ⟶ u.pullback.obj B) ⥤ PrimitiveEndpointFiber u A B :=
  Discrete.functor (primitiveStrictObject u A B)

/-- The explicit unit comparison uses both specified endpoint identifications. -/
noncomputable def primitiveEndpointUnitIso
    (u : Interpretation S T) (A : Model S) (B : Model T) :
    𝟭 (PrimitiveEndpointFiber u A B) ≅
      primitiveEndpointReadout u A B ⋙ primitiveEndpointStrictInverse u A B :=
  NatIso.ofComponents (fun X =>
    asIso (primitiveFiberHomOfStrictEq
      (strictPrimitiveHom_strictObject (strictPrimitiveHom X)).symm))
    (fun _ => primitiveFiberHom_unique _ _)

/-- The explicit counit is the equality obtained by reading the inserted model arrow. -/
noncomputable def primitiveEndpointCounitIso
    (u : Interpretation S T) (A : Model S) (B : Model T) :
    primitiveEndpointStrictInverse u A B ⋙ primitiveEndpointReadout u A B ≅
      𝟭 (Discrete (A ⟶ u.pullback.obj B)) :=
  Discrete.natIso (fun h => Discrete.eqToIso (strictPrimitiveHom_strictObject h.as))

/-- The specified-endpoint two-fiber is equivalent to the discrete full model Hom set. -/
noncomputable def primitiveEndpointFiberEquivalence
    (u : Interpretation S T) (A : Model S) (B : Model T) :
    PrimitiveEndpointFiber u A B ≌ Discrete (A ⟶ u.pullback.obj B) where
  functor := primitiveEndpointReadout u A B
  inverse := primitiveEndpointStrictInverse u A B
  unitIso := primitiveEndpointUnitIso u A B
  counitIso := primitiveEndpointCounitIso u A B
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- The equivalence reads exactly the transported original primitive carrier family. -/
theorem primitiveEndpointFiberEquivalence_apply (X : PrimitiveEndpointFiber u A B)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    ((primitiveEndpointFiberEquivalence u A B).functor.obj X).as.hom.onSort s x =
      (primitiveTargetIdentification X).hom.hom.onSort (u.onSort s)
        (X.fst.comparison.onSort s ((primitiveSourceIdentification X).inv.hom.onSort s x)) :=
  strictPrimitiveHom_apply X s x

end SHIGURE.SemanticChanges
