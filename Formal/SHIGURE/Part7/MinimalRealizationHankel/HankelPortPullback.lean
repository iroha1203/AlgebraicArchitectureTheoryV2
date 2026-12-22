import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelCoordinates

/-!
# Naturality of a named input and output coordinate

The public queries of Corollary 20.17 are evaluated on the actual
unit sections of the fixed free ports. Their values change by the
scheme's own structure-sheaf map on each open.

## Implementation notes

We compare projections by precomposing with the pulled-back free
generators. The adjunction then identifies the comparison on the
structure module with the given homomorphism of section rings. This
works when the inverse image of an affine open is not affine.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.SchemeDescent

noncomputable section

universe u

variable {X Y : Scheme.{u}} {m n : ℕ}

/-- The scalar sheaf used by the fixed free ports. -/
private abbrev coordinateUnit (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- A basis generator of the input port. -/
private abbrev generator (X : Scheme.{u}) (i : ULift.{u} (Fin m)) :
    coordinateUnit X ⟶ freeModule X m :=
  SheafOfModules.ιFree (R := X.ringCatSheaf) i

/-- The dual coordinate of a basis generator of the output port. -/
private abbrev coordinateProjection (X : Scheme.{u}) (j : ULift.{u} (Fin n)) :
    freeModule X n ⟶ coordinateUnit X :=
  (freeSheafProductIso X n).hom ≫ Pi.π (fun _ : ULift.{u} (Fin n) => coordinateUnit X) j

/-- The pullback comparison induced by the map of structure sheaves. -/
private abbrev unitComparison (f : Y ⟶ X) :
    (Scheme.Modules.pullback f).obj (coordinateUnit X) ⟶ coordinateUnit Y :=
  SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom

/-- Pullback of an input generator retains the coordinate's name. -/
private theorem generator_pullback (f : Y ⟶ X) (i : ULift.{u} (Fin m)) :
    (Scheme.Modules.pullback f).map (generator X i) ≫ (freeModuleSheafPullbackIso f m).hom =
      unitComparison f ≫ generator Y i := by
  letI : (TopologicalSpace.Opens.map f.base).Final := ⟨fun U => by
    let T : StructuredArrow U (TopologicalSpace.Opens.map f.base) :=
      StructuredArrow.mk (homOfLE (show U ≤ f ⁻¹ᵁ (⊤ : X.Opens) from by simp))
    exact isConnected_of_isTerminal _ (x := T)
      { lift := fun A => StructuredArrow.homMk (homOfLE le_top)
        uniq := fun A m _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _) }⟩
  exact SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom f.toRingCatSheafHom i

/-- Pullback of an output projection is the projection with that same name. -/
private theorem coordinateProjection_pullback (f : Y ⟶ X) (j : ULift.{u} (Fin n)) :
    (freeModuleSheafPullbackIso f n).hom ≫ coordinateProjection Y j =
      (Scheme.Modules.pullback f).map (coordinateProjection X j) ≫ unitComparison f := by
  let F := Scheme.Modules.pullback f
  apply Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit F _ _
      (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) (ULift.{u} (Fin n))))
  intro i
  change F.map (generator X i) ≫ _ = F.map (generator X i) ≫ _
  rw [← Category.assoc, generator_pullback, Category.assoc, ← F.map_comp_assoc]
  have pairing (Z : Scheme.{u}) :
      generator Z i ≫ coordinateProjection Z j = if i = j then 𝟙 _ else 0 :=
    freeSheafProductIso_ι_π Z n i j
  rw [pairing, pairing]
  split <;> simp

/-- A scalar comparison after adjunction is equality of the corresponding
unit-section values on the inverse image open. -/
private theorem scalar_pullback (f : Y ⟶ X) (g : coordinateUnit X ⟶ coordinateUnit X)
    (h : coordinateUnit Y ⟶ coordinateUnit Y)
    (comm : (Scheme.Modules.pullback f).map g ≫ unitComparison f = unitComparison f ≫ h)
    (U : X.Opens) :
    (f.app U) (g.val.app (op U) (1 : Γ(X, U))) =
      h.val.app (op (f ⁻¹ᵁ U)) (1 : Γ(Y, f ⁻¹ᵁ U)) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have unit : adj.homEquiv _ _ (unitComparison f) =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
  have he := congrArg (adj.homEquiv _ _) comm
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, unit] at he
  have hs := congrArg (fun k => k.val.app (op U) (1 : Γ(X, U))) he
  change (f.app U) (g.val.app (op U) (1 : Γ(X, U))) =
    h.val.app (op (f ⁻¹ᵁ U)) ((f.app U) 1) at hs
  exact hs.trans (congrArg (h.val.app (op (f ⁻¹ᵁ U))) (map_one (f.app U).hom))

/-- The map of the pulled-back free ports in the fixed coordinates of the new scheme. -/
def pullbackPortMap (f : Y ⟶ X) (g : freeModule X m ⟶ freeModule X n) :
    freeModule Y m ⟶ freeModule Y n :=
  (freeModuleSheafPullbackIso f m).inv ≫ (Scheme.Modules.pullback f).map g ≫
    (freeModuleSheafPullbackIso f n).hom

/-- Every entry, including entries with nilpotent coefficients, is transported
by the actual map on sections under arbitrary scheme pullback. -/
theorem portMatrix_pullback (f : Y ⟶ X) (g : freeModule X m ⟶ freeModule X n)
    (U : X.Opens) :
    portMatrix (pullbackPortMap f g) (f ⁻¹ᵁ U) = (portMatrix g U).map (f.app U).hom := by
  ext j i
  rw [Matrix.map_apply, portMatrix_apply, portMatrix_apply]
  symm
  apply scalar_pullback f
  change (Scheme.Modules.pullback f).map
    (generator X ⟨i⟩ ≫ g ≫ coordinateProjection X ⟨j⟩) ≫ unitComparison f =
    unitComparison f ≫ generator Y ⟨i⟩ ≫ pullbackPortMap f g ≫ coordinateProjection Y ⟨j⟩
  rw [Functor.map_comp, Functor.map_comp, pullbackPortMap]
  simp only [Category.assoc]
  rw [← coordinateProjection_pullback, ← Category.assoc (unitComparison f),
    ← generator_pullback, Category.assoc, Iso.hom_inv_id_assoc]

/-- Restricting further to an arbitrary smaller open uses the same entrywise
section-ring homomorphism used in affine changes of coefficients. -/
theorem portMatrix_pullbackLE (f : Y ⟶ X) (g : freeModule X m ⟶ freeModule X n)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    portMatrix (pullbackPortMap f g) V = (portMatrix g U).map (f.appLE U V h).hom := by
  rw [← portMatrix_restrict _ h, portMatrix_pullback]
  rfl

end

end SHIGURE.MinimalScheme
