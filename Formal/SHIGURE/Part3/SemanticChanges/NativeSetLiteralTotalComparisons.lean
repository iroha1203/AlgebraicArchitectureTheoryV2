import Formal.SHIGURE.Part3.SemanticChanges.NativeSetTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedIsoPairEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTotalFixedInterpretationReadout

/-! # Literal fixed-model comparisons in the native Set total category

The endpoint maps of every literal comparison retain their prescribed shared
carriers. Their square supplies both actual Set comparison equations after
transport from the quotient pullback to the chosen representative. The
comparison is evaluated in the original total-model change groupoid.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetTotalConsumers

open CategoryTheory
open LiteralMixed

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Regard the same original H as a primitive change at its existing interpretation. -/
def literalPrimitive (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    PrimitiveComparisonGroupoid (representative f) :=
  ⟨(readSource f D C).model, (readTarget f D C).model, literalRaw f D C⟩

/-- The primitive fixed-interpretation insertion is the existing literal total object. -/
theorem fixedPrimitiveObject_literalPrimitive (f : P ⟶ Q) (D : Structure K)
    (C : ComparisonFixedModel f D) :
    fixedPrimitiveObject (literalPrimitive f D C) = literalTotal f D C := rfl

/-- For Theorem 7.6, equality of the two pullback functors transports the fixed comparison square to
the chosen representative. -/
private theorem square_transport {A B : Type*} [Category* A] [Category* B]
    {F G : A ⥤ B} (same : G = F) {X Y : A} {U V : B} (a : U ⟶ V) (b : X ⟶ Y)
    (H : U ⟶ F.obj X) (H' : V ⟶ F.obj Y) :
    a ≫ H' = H ≫ F.map b ↔
      a ≫ (H' ≫ eqToHom (congrArg (fun I : A ⥤ B => I.obj Y) same.symm)) =
        (H ≫ eqToHom (congrArg (fun I : A ⥤ B => I.obj X) same.symm)) ≫ G.map b := by
  subst G
  simp only [eqToHom_refl, Category.comp_id]

/-- The original whole FixedHom square is equivalent to the representative-valued primitive square. -/
theorem literalPrimitive_square_iff (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    (a : readSource f D C ≅ readSource f D C') (b : readTarget f D C ≅ readTarget f D C') :
    (a.hom ≫ comparisonStateHom f D C' =
      comparisonStateHom f D C ≫ (ClosedFixedTheory.pullback D f).map b.hom) ↔
      (∀ s x, (literalRaw f D C').onSort s ((FixedModel.Hom.modelHom a.hom).hom.onSort s x) =
        (FixedModel.Hom.modelHom b.hom).hom.onSort ((representative f).onSort s)
          ((literalRaw f D C).onSort s x)) := by
  refine Iff.trans ?_ (PrimitiveComparison.comm_iff
    (X := literalPrimitive f D C) (Y := literalPrimitive f D C')
    (FixedModel.forget.mapIso a) (FixedModel.forget.mapIso b)).symm
  have transport := square_transport (representative_pullback f)
    (FixedModel.Hom.modelHom a.hom) (FixedModel.Hom.modelHom b.hom)
    (FixedModel.Hom.modelHom (comparisonStateHom f D C))
    (FixedModel.Hom.modelHom (comparisonStateHom f D C'))
  change _ ↔ FixedModel.Hom.modelHom a.hom ≫ (literalRaw f D C').toModelHom =
    (literalRaw f D C).toModelHom ≫ (representative f).pullback.map (FixedModel.Hom.modelHom b.hom)
  unfold literalRaw
  simp only [PrimitiveModelMap.toModelHom_ofModelHom, representativeModelHom]
  refine Iff.trans ?_ transport
  constructor
  · intro same
    exact congrArg (fun k => FixedModel.Hom.modelHom k) same
  · intro same
    exact FixedModel.Hom.ext same

/-- Every original literal mixed isomorphism generates a comparison at the actual interpretation. -/
def literalPrimitiveComparison (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} (g : C ≅ C') :
    PrimitiveComparison (literalPrimitive f D C) (literalPrimitive f D C') where
  sourceIso := FixedModel.forget.mapIso (readSourceIso f D g)
  targetIso := FixedModel.forget.mapIso (readTargetIso f D g)
  comm := (literalPrimitive_square_iff f D _ _).1 (comparisonStateHom_square f D g.hom)

/-- The actual four components and both actual κ equations of a literal fixed comparison. -/
def literalTotalRawComparison (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} (g : C ≅ C') :
    SetTotalComparison (literalTotal f D C).comparison (literalTotal f D C').comparison :=
  fixedPrimitiveRawComparison (literalPrimitiveComparison f D g)

/-- Map a literal fixed comparison to the actual Set total groupoid. -/
def literalTotalComparison (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} (g : C ≅ C') :
    (literalTotal f D C).toCore ⟶ (literalTotal f D C').toCore :=
  primitiveTotalComparisonFunctor.map
    (PrimitiveTotalComparison.toHom (literalTotalRawComparison f D g))

/-- Its real source and target theory isomorphisms and whole states, after actual total readback. -/
theorem literalTotalComparison_readback (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} (g : C ≅ C') :
    (setTotalComparisonChangeHomEquiv _ _).symm (literalTotalComparison f D g) =
      literalTotalRawComparison f D g := by
  change PrimitiveTotalComparison.ofHom
    (PrimitiveTotalComparison.toHom (literalTotalRawComparison f D g)) = _
  exact PrimitiveTotalComparison.ofHom_toHom _

/-- The whole read-back fixed source and target state isomorphisms, including identity units. -/
theorem literalTotalRawComparison_data (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} (g : C ≅ C') :
    (literalTotalRawComparison f D g).val =
      ⟨Iso.refl P.theory, Iso.refl Q.theory,
        FixedModel.forget.mapIso (readSourceIso f D g) ≪≫
          primitiveIdentityStateIso P.theory (readSource f D C').model,
        FixedModel.forget.mapIso (readTargetIso f D g) ≪≫
          primitiveIdentityStateIso Q.theory (readTarget f D C').model⟩ := rfl

end SHIGURE.SemanticChanges.NativeSetTotalConsumers
