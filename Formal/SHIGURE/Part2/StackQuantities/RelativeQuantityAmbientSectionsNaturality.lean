import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityScalarAlgebraRestriction

/-! # Naturality of actual ambient algebra sections

Native scalar evaluation reflects the actual direct-image algebra square.
The original algebra adjunction then identifies restriction of sections,
and the original fiberwise algebra functor identifies structural transport.
No Law or residual-source condition is used.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualScalarEvaluation
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe u

/-- An ordinary adjunction carries a native scalar square into direct image. -/
private theorem scalar_square_adjoint {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {M V : C} {N W : D}
    (a : L.obj M ⟶ N) (b : M ⟶ V) (c : N ⟶ W) (v : L.obj V ⟶ W)
    (square : a ≫ c = L.map b ≫ v) :
    adj.homEquiv M N a ≫ R.map c = b ≫ adj.homEquiv V W v := by
  rw [← adj.homEquiv_naturality_right, square, adj.homEquiv_naturality_left]

/-- The faithful underlying section functions reflect a scalar algebra
square from its actual module-adjoint square. -/
private theorem algebra_scalar_square_of_native {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} {B : Under Y.sheaf}
    (a : A ⟶ (pushforwardAlgebra f).obj B)
    (b : A ⟶ Under.mk (𝟙 X.sheaf)) (c : B ⟶ Under.mk (𝟙 Y.sheaf))
    (square :
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
          (algebraUnderlyingDirectImageMap f a) ≫
        (algebraUnderlyingFunctor Y).map c ≫ (unitAlgebraUnderlyingIso Y).hom =
      (Scheme.Modules.pullback f).map
        ((algebraUnderlyingFunctor X).map b ≫ (unitAlgebraUnderlyingIso X).hom) ≫
          (RealizationFamilies.unitModulePullbackIso f).hom) :
    a ≫ (pushforwardAlgebra f).map c ≫ (pushforwardAlgebraUnitIso f).hom =
      b ≫ QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage f := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have hm := scalar_square_adjoint adj
    ((adj.homEquiv _ _).symm (algebraUnderlyingDirectImageMap f a))
    ((algebraUnderlyingFunctor X).map b ≫ (unitAlgebraUnderlyingIso X).hom)
    ((algebraUnderlyingFunctor Y).map c ≫ (unitAlgebraUnderlyingIso Y).hom)
    (RealizationFamilies.unitModulePullbackIso f).hom square
  rw [Equiv.apply_symm_apply, RealizationFamilies.unitModulePullbackIso_homEquiv] at hm
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  ext U m
  have hp := congrArg (fun e => e.val.app U m) hm
  change c.right.val.app (op (f ⁻¹ᵁ U.unop)) (a.right.val.app U m) =
    f.app U.unop (b.right.val.app U m) at hp
  change c.right.val.app (op (f ⁻¹ᵁ U.unop)) (a.right.val.app U m) =
    (QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage f).right.val.app U
      (b.right.val.app U m)
  rw [QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage, Under.mkIdInitial_to_right]
  exact hp

/-- Actual native evaluation of two sections determines their original
algebra transition square on any structural arrow. -/
theorem ambientSection_directImage_square_of_native {F : StackGeometry.SchemePF.{u}}
    (C : QuasiCoherentAlgebraOnStack F) {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (s : C.sections T.fiber) (t : C.sections T'.fiber)
    (square : (algebraModuleOnStack C).transition f ≫
        (algebraUnderlyingFunctor T'.base).map t ≫ (unitAlgebraUnderlyingIso T'.base).hom =
      (Scheme.Modules.pullback f.base).map
        ((algebraUnderlyingFunctor T.base).map s ≫ (unitAlgebraUnderlyingIso T.base).hom) ≫
          (RealizationFamilies.unitModulePullbackIso f.base).hom) :
    C.transition f ≫ (pushforwardAlgebra f.base).map t ≫ (pushforwardAlgebraUnitIso f.base).hom =
      s ≫ QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage f.base :=
  algebra_scalar_square_of_native f.base (C.transition f) s t square

/-- Over the identity scheme map the actual direct-image scalar square
is the original algebra square, through the native identity comparison. -/
private theorem identity_scalar_square {X : Scheme.{u}} {A B : Under X.sheaf}
    (a : A ⟶ (pushforwardAlgebra (𝟙 X)).obj B)
    (b : A ⟶ Under.mk (𝟙 X.sheaf)) (c : B ⟶ Under.mk (𝟙 X.sheaf))
    (square : a ≫ (pushforwardAlgebra (𝟙 X)).map c ≫
        (pushforwardAlgebraUnitIso (𝟙 X)).hom =
      b ≫ QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage (𝟙 X)) :
    (a ≫ (pushforwardAlgebraId X).hom.app B) ≫ c = b := by
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  ext U m
  have hp := congrArg (fun e => e.right.val.app U m) square
  change c.right.val.app U (a.right.val.app U m) =
    (QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage (𝟙 X)).right.val.app U
      (b.right.val.app U m) at hp
  rw [QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage, Under.mkIdInitial_to_right] at hp
  exact hp

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- Actual ambient scalar sections of original quantities commute with
every structural arrow in their original algebra direct-image form. -/
theorem quantityAmbientSections_directImage_restrict {T T' : CoGrothendieck F} (f : T' ⟶ T)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    (P.symmetricAlgebra valid atlas hA).transition f ≫
      (pushforwardAlgebra f.base).map
        (quantityAmbientSectionsEquiv P valid atlas hA T'
          (fun j => carrier_locallySplit_along valid.1 f j (hD j))
          (restrictOriginalQuantities P valid f q)) ≫
      (pushforwardAlgebraUnitIso f.base).hom =
    quantityAmbientSectionsEquiv P valid atlas hA T hD q ≫
      QuasiCoherentAlgebraOnStack.baseAlgebraToDirectImage f.base :=
  ambientSection_directImage_square_of_native (P.symmetricAlgebra valid atlas hA) f _ _
    (quantityAmbientSectionsValue_restrict P valid atlas hA f q)

/-- The actual ambient section correspondence commutes with arbitrary
scheme restriction of the original quantity family. -/
theorem quantityAmbientSectionsEquiv_restrict {S T : Scheme.{u}} (f : S ⟶ T)
    (b : F.obj (.mk (op T)))
    {hD : ∀ j, (B.setCarrier (⟨T,b⟩ : CoGrothendieck F) j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P (⟨T,b⟩ : CoGrothendieck F) hD (unitModule T)) :
    quantityAmbientSectionsEquiv P valid atlas hA (CoGrothendieck.domainCartesianLift b f)
      (fun j => carrier_locallySplit_along valid.1 (CoGrothendieck.cartesianLift b f) j (hD j))
      (restrictOriginalQuantities P valid (CoGrothendieck.cartesianLift b f) q) =
    (P.symmetricAlgebra valid atlas hA).restrictedSection f b
      (quantityAmbientSectionsEquiv P valid atlas hA (⟨T,b⟩ : CoGrothendieck F) hD q) := by
  apply ((P.symmetricAlgebra valid atlas hA).sectionDirectImageEquiv f b).injective
  rw [QuasiCoherentAlgebraOnStack.restrictedSection_directImage,
    QuasiCoherentAlgebraOnStack.sectionDirectImageEquiv_apply]
  exact quantityAmbientSections_directImage_restrict P valid atlas hA
    (CoGrothendieck.cartesianLift b f) q

/-- The actual ambient section correspondence respects the original
structure action, with contravariant quantity restriction along its inverse. -/
theorem quantityAmbientSectionsEquiv_structure (T : Scheme.{u})
    {x y : F.obj (.mk (op T))} (h : x ⟶ y)
    {hD : ∀ j, (B.setCarrier (⟨T,x⟩ : CoGrothendieck F) j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P (⟨T,x⟩ : CoGrothendieck F) hD (unitModule T)) :
    letI := hA.2.1 T
    quantityAmbientSectionsEquiv P valid atlas hA (⟨T,y⟩ : CoGrothendieck F)
      (fun j => carrier_locallySplit_along valid.1 ((CoGrothendieck.ι F T).map (inv h)) j (hD j))
      (restrictOriginalQuantities P valid ((CoGrothendieck.ι F T).map (inv h)) q) =
    ((P.symmetricAlgebra valid atlas hA).sectionsFunctor T).map h
      (quantityAmbientSectionsEquiv P valid atlas hA (⟨T,x⟩ : CoGrothendieck F) hD q) := by
  letI := hA.2.1 T
  let C := P.symmetricAlgebra valid atlas hA
  let f := (CoGrothendieck.ι F T).map (inv h)
  let s := quantityAmbientSectionsEquiv P valid atlas hA (⟨T,x⟩ : CoGrothendieck F) hD q
  let t := quantityAmbientSectionsEquiv P valid atlas hA (⟨T,y⟩ : CoGrothendieck F)
    (fun j => carrier_locallySplit_along valid.1 f j (hD j)) (restrictOriginalQuantities P valid f q)
  have hd := quantityAmbientSections_directImage_restrict P valid atlas hA f q
  have hn : (C.algebraFunctor T).map (inv h).op ≫ t = s :=
    identity_scalar_square (C.transition f) s t hd
  let e := (C.algebraFunctor T).mapIso (asIso h).op
  change t = e.hom ≫ s
  calc
    t = e.hom ≫ (e.inv ≫ t) := (e.hom_inv_id_assoc t).symm
    _ = e.hom ≫ s := congrArg (e.hom ≫ ·) hn

end SHIGURE.StackQuantities.ResidualScalarEvaluation
