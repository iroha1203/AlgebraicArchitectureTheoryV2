import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChanges
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricSheafDegreeExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualModelExamples
import Formal.SHIGURE.Part2.Marked.SheafChartComparison
import Formal.SHIGURE.Part1.PullbackComparison

/-! # Actual models and noninvertible state changes before descent

The three original sort roles, binary input, nullary parameter and observation
are retained. Zero primitives give a degree-zero instance of the original
nonempty equation theory. The state can collapse while parameter and value
components stay identities. A different actual Law fails on the same sheaf
structure, witnessed by the unit section over Spec ℤ.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.SheafPolynomialBasicExamples

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open SHIGURE.SemanticChanges
open ActualModelExamples

/-- The actual scheme used to witness failure of an original Part I Law. -/
def base : Scheme := Spec (.of ℤ)

/-- The same zero primitive is defined independently on all actual test schemes. -/
def zeroStructure (X : Scheme) : SheafPolynomialStructure X signature where
  carrier _ := unitModule X
  total _ := SymmetricSheafDegreeExamples.zeroNaturalMap _ _
  quantity _ := SymmetricSheafDegreeExamples.zeroNaturalMap _ _

/-- The original three sorts all have the stipulated rank one. -/
theorem zeroStructure_rank (X : Scheme) (s : signature.SortType) :
    IsFiniteLocallyFreeOfRank ((zeroStructure X).carrier s) 1 := by
  apply (RealizationFamilies.Marked.freeModuleSheaf_finiteLocallyFreeOfRank X 1).ofIso
  exact coproductUniqueIso (fun _ : ULift (Fin 1) => unitModule X)

/-- Each primitive, including the nullary parameter, has degree bound zero. -/
def zeroBounds : SheafPolynomialDegreeBounds signature := ⟨fun _ => 0, fun _ => 0⟩

/-- Generic affine coordinates verify the separate boundedness predicate. -/
theorem zeroStructure_bounded (X : Scheme) : (zeroStructure X).HasDegreeBounds zeroBounds :=
  ⟨fun _ => SymmetricSheafDegreeExamples.zero_hasDegreeLE_zero _ _,
    fun _ => SymmetricSheafDegreeExamples.zero_hasDegreeLE_zero _ _⟩

/-- The actual quantity/mix-at-zero Law holds on every test, with its original evaluator. -/
theorem zeroStructure_laws (X Y : Scheme) (g : Y ⟶ X) :
    theory.Holds ((zeroStructure X).toStructure Y g) := by
  intro name
  apply (Law.holds_equality_totalValue_iff quantityTerm mixAtZero _).2
  intro xs
  rfl

/-- These independent sheaf operations define an actual rank-one model of the original theory. -/
def zeroModel (X : Scheme) : SheafPolynomialModel X theory (fun _ => 1) zeroBounds :=
  ⟨zeroStructure X, zeroStructure_rank X, zeroStructure_bounded X, zeroStructure_laws X⟩

/-- A legitimate state collapse fixes both independent parameter and value carriers. -/
def collapseMaps (X : Scheme) :
    SheafPolynomialCarrierMaps (Interpretation.identity theory) (zeroModel X) (zeroModel X)
  | .state => 0
  | .parameter => 𝟙 _
  | .value => 𝟙 _

/-- The original shared parameter component is the actual sheaf identity. -/
@[simp] theorem collapseMaps_parameter (X : Scheme) : collapseMaps X .parameter = 𝟙 _ := rfl

/-- The original shared observation-value component is the actual sheaf identity. -/
@[simp] theorem collapseMaps_value (X : Scheme) : collapseMaps X .value = 𝟙 _ := rfl

/-- The raw collapse preserves the original primitives on each actual test. -/
def collapseStructureMap (X Y : Scheme) (g : Y ⟶ X) :
    StructureMap ((zeroStructure X).toStructure Y g) ((zeroStructure X).toStructure Y g) where
  onSort := (collapseMaps X).eval Y g
  total_comm f xs := by
    change (0 : ModulePoint (unitModule X) g) ≫
      (Scheme.Modules.pullback g).map (collapseMaps X (signature.totalArity f).output) = 0
    simp only [Limits.zero_comp]
  relation_mem r := nomatch r
  partial_mem p := nomatch p
  partial_comm p := nomatch p
  quantity_comm q xs := by
    change (0 : ModulePoint (unitModule X) g) ≫
      (Scheme.Modules.pullback g).map (collapseMaps X .state) = 0
    simp only [Limits.zero_comp]

/-- Equality transport in the native category is the carrier equality transport. -/
private theorem modelEqToHom_onSort {A B : Model theory} (h : A = B) (s) :
    (eqToHom h).hom.onSort s = cast (congrArg (fun M : Model theory => M.obj.carrier s) h) := by
  cases h
  rfl

/-- Native identity pullback changes no endpoint, including its whole Law structure. -/
private theorem identityTarget (A : Model theory) :
    (Interpretation.identity theory).pullback.obj A = A :=
  congrArg (fun F : Model theory ⥤ Model theory => F.obj A)
    (Interpretation.pullback_identity theory)

/-- The collapse is an arrow of the actual native model category on every original test. -/
def collapseModelHom (X Y : Scheme) (g : Y ⟶ X) :
    (zeroModel X).toModel Y g ⟶
      (Interpretation.identity theory).pullback.obj ((zeroModel X).toModel Y g) :=
  (ObjectProperty.homMk (collapseStructureMap X Y g) :
    (zeroModel X).toModel Y g ⟶ (zeroModel X).toModel Y g) ≫
      eqToHom (identityTarget ((zeroModel X).toModel Y g)).symm

/-- Reading the native arrow recovers each originally supplied sheaf map. -/
theorem collapseModelHom_onSort (X Y : Scheme) (g : Y ⟶ X) (s) (x) :
    (collapseModelHom X Y g).hom.onSort s x = (collapseMaps X).eval Y g s x := by
  rw [collapseModelHom, Model.comp_apply, modelEqToHom_onSort]
  simp only [cast_eq]
  rfl

/-- The independently given collapse maps satisfy the full original translated graph conditions. -/
theorem collapse_preserves (X : Scheme) :
    SheafPolynomialPreserves (Interpretation.identity theory) (zeroModel X) (zeroModel X)
      (collapseMaps X) := by
  intro Y g
  have h := (PrimitiveModelMap.ofModelHom (collapseModelHom X Y g)).property
  have same : (collapseModelHom X Y g).hom.onSort = (collapseMaps X).eval Y g :=
    funext fun s => funext fun x => collapseModelHom_onSort X Y g s x
  exact same ▸ h

/-- A whole polynomial change fixes the parameter/value sheaves and collapses the state. -/
def collapseChange (X : Scheme) :
    SheafPolynomialChange (Interpretation.identity theory) (zeroModel X) (zeroModel X) :=
  ⟨collapseMaps X, collapse_preserves X⟩

/-- The original unit section, regarded as a point of the identity pullback. -/
def unitPoint : ModulePoint (unitModule base) (𝟙 base) :=
  (Scheme.Modules.pullbackId base).inv.app (unitModule base)

/-- The unit section is nonzero in the actual sheaf of modules over Spec ℤ. -/
theorem unitPoint_ne_zero : unitPoint ≠ 0 := by
  letI : Nontrivial Γ(base, ⊤) :=
    (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv.surjective.nontrivial
  intro h
  have hi : (𝟙 (unitModule base) : unitModule base ⟶ unitModule base) = 0 := by
    calc
      _ = unitPoint ≫ (Scheme.Modules.pullbackId base).hom.app (unitModule base) :=
        ((Scheme.Modules.pullbackId base).app (unitModule base)).inv_hom_id.symm
      _ = 0 := by rw [h, zero_comp]
  have h10 := congrArg (fun f : unitModule base ⟶ unitModule base =>
    f.val.app (op ⊤) (1 : Γ(base, ⊤))) hi
  change (1 : Γ(base, ⊤)) = 0 at h10
  exact one_ne_zero h10

/-- The actual state component is noninjective although both fixed components are identities. -/
theorem collapseChange_not_injective :
    ¬ Function.Injective
      (((collapseChange base).toPrimitiveChange base (𝟙 base)).comparison.onSort .state) := by
  intro h
  have same : ((collapseChange base).toPrimitiveChange base (𝟙 base)).comparison.onSort
      .state unitPoint =
    ((collapseChange base).toPrimitiveChange base (𝟙 base)).comparison.onSort .state
      (0 : ModulePoint (unitModule base) (𝟙 base)) := by
    change unitPoint ≫ (Scheme.Modules.pullback (𝟙 base)).map (0 : unitModule base ⟶ _) =
      (0 : ModulePoint (unitModule base) (𝟙 base)) ≫
        (Scheme.Modules.pullback (𝟙 base)).map (0 : unitModule base ⟶ _)
    rw [(Scheme.Modules.pullback (𝟙 base)).map_zero, comp_zero, comp_zero]
  exact unitPoint_ne_zero (h same)

/-- The same actual polynomial structure fails the original equation q(x)=x. -/
theorem falseLaw_not_holds :
    ¬ (Law.equality quantityTerm (.var .here)).Holds
      ((zeroStructure base).toStructure base (𝟙 base)) := by
  intro h
  have value := (Law.holds_equality_totalValue_iff quantityTerm (.var .here) _).1 h
    (Assignment.cons unitPoint Assignment.empty)
  change (0 : ModulePoint (unitModule base) (𝟙 base)) = unitPoint at value
  exact unitPoint_ne_zero value.symm

/-- The same independent zero operations on any actual family of sheaf carriers. -/
def zeroStructureOn (X : Scheme.{0}) (E : SortName → X.Modules) : SheafPolynomialStructure X signature where
  carrier := E
  total _ := SymmetricSheafDegreeExamples.zeroNaturalMap _ _
  quantity _ := SymmetricSheafDegreeExamples.zeroNaturalMap _ _

/-- These operations satisfy the original nonempty equation theory on every test. -/
theorem zeroStructureOn_laws (X : Scheme.{0}) (E : SortName → X.Modules) (Y : Scheme) (g : Y ⟶ X) :
    theory.Holds ((zeroStructureOn X E).toStructure Y g) := by
  intro name
  apply (Law.holds_equality_totalValue_iff quantityTerm mixAtZero _).2
  intro xs
  rfl

/-- Zero operations retain the independent generic degree bound on arbitrary carriers. -/
theorem zeroStructureOn_bounded (X : Scheme.{0}) (E : SortName → X.Modules) :
    (zeroStructureOn X E).HasDegreeBounds zeroBounds :=
  ⟨fun _ => SymmetricSheafDegreeExamples.zero_hasDegreeLE_zero _ _,
    fun _ => SymmetricSheafDegreeExamples.zero_hasDegreeLE_zero _ _⟩

/-- Only the variable state has rank two; the two shared fixed carriers remain unchanged. -/
def rectangularCarriers (X : Scheme.{0}) : SortName → X.Modules
  | .state => RealizationFamilies.Marked.freeModuleSheaf X 2
  | .parameter => unitModule X
  | .value => unitModule X

/-- The target ranks are independent of the rank-one source. -/
def rectangularRank : SortName → ℕ
  | .state => 2
  | .parameter => 1
  | .value => 1

/-- The actual target sheaves have these distinct prescribed ranks. -/
theorem rectangularCarriers_rank (X : Scheme.{0}) (s : SortName) :
    IsFiniteLocallyFreeOfRank (rectangularCarriers X s) (rectangularRank s) := by
  cases s with
  | state => exact RealizationFamilies.Marked.freeModuleSheaf_finiteLocallyFreeOfRank X 2
  | parameter => exact zeroStructure_rank X .parameter
  | value => exact zeroStructure_rank X .value

/-- The rectangular target is an actual lawful model with its independent carrier ranks. -/
def rectangularTarget (X : Scheme.{0}) : SheafPolynomialModel X theory rectangularRank zeroBounds :=
  ⟨zeroStructureOn X (rectangularCarriers X), rectangularCarriers_rank X,
    zeroStructureOn_bounded X _, zeroStructureOn_laws X _⟩

/-- A genuine rectangular state map fixes the parameter and observation-value sheaves literally. -/
def rectangularMaps (X : Scheme.{0}) :
    SheafPolynomialCarrierMaps (Interpretation.identity theory) (zeroModel X) (rectangularTarget X)
  | .state => 0
  | .parameter => 𝟙 _
  | .value => 𝟙 _

/-- Every original primitive commutes with the rectangular map on all test schemes. -/
def rectangularStructureMap (X Y : Scheme.{0}) (g : Y ⟶ X) :
    StructureMap ((zeroModel X).toModel Y g).obj ((rectangularTarget X).toModel Y g).obj where
  onSort := (rectangularMaps X).eval Y g
  total_comm f xs := by
    change (0 : ModulePoint (unitModule X) g) ≫
      (Scheme.Modules.pullback g).map (rectangularMaps X (signature.totalArity f).output) = 0
    exact zero_comp
  relation_mem r := nomatch r
  partial_mem p := nomatch p
  partial_comm p := nomatch p
  quantity_comm q xs := by
    change (0 : ModulePoint (unitModule X) g) ≫
      (Scheme.Modules.pullback g).map (rectangularMaps X .state) = 0
    exact zero_comp

/-- The actual native model arrow retains endpoints with distinct prescribed ranks. -/
def rectangularModelHom (X Y : Scheme.{0}) (g : Y ⟶ X) :
    (zeroModel X).toModel Y g ⟶
      (Interpretation.identity theory).pullback.obj ((rectangularTarget X).toModel Y g) :=
  (ObjectProperty.homMk (rectangularStructureMap X Y g) :
    (zeroModel X).toModel Y g ⟶ (rectangularTarget X).toModel Y g) ≫
      eqToHom (identityTarget ((rectangularTarget X).toModel Y g)).symm

/-- Native evaluation retains every original rectangular sheaf component. -/
theorem rectangularModelHom_onSort (X Y : Scheme.{0}) (g : Y ⟶ X) (s) (x) :
    (rectangularModelHom X Y g).hom.onSort s x = (rectangularMaps X).eval Y g s x := by
  rw [rectangularModelHom, Model.comp_apply, modelEqToHom_onSort]
  simp only [cast_eq]
  rfl

/-- The independently given rectangular components satisfy all original translated graph conditions. -/
theorem rectangular_preserves (X : Scheme.{0}) :
    SheafPolynomialPreserves (Interpretation.identity theory) (zeroModel X) (rectangularTarget X)
      (rectangularMaps X) := by
  intro Y g
  have h := (PrimitiveModelMap.ofModelHom (rectangularModelHom X Y g)).property
  have same : (rectangularModelHom X Y g).hom.onSort = (rectangularMaps X).eval Y g :=
    funext fun s => funext fun x => rectangularModelHom_onSort X Y g s x
  exact same ▸ h

/-- The whole change has a rank-one source and rank-two target state, with fixed shared sorts. -/
def rectangularChange (X : Scheme.{0}) :
    SheafPolynomialChange (Interpretation.identity theory) (zeroModel X) (rectangularTarget X) :=
  ⟨rectangularMaps X, rectangular_preserves X⟩

/-- Both shared components of this genuine rectangular change are actual identity sheaf maps. -/
theorem rectangularChange_fixed (X : Scheme.{0}) :
    (rectangularChange X).onSort .parameter = 𝟙 (unitModule X) ∧
      (rectangularChange X).onSort .value = 𝟙 (unitModule X) := ⟨rfl, rfl⟩

/-- A genuine rectangular change may forget states while retaining both shared identities. -/
theorem rectangularChange_not_injective :
    ¬ Function.Injective
      (((rectangularChange base).toPrimitiveChange base (𝟙 base)).comparison.onSort .state) := by
  intro h
  have same : ((rectangularChange base).toPrimitiveChange base (𝟙 base)).comparison.onSort
      .state unitPoint =
    ((rectangularChange base).toPrimitiveChange base (𝟙 base)).comparison.onSort
      .state (0 : ModulePoint (unitModule base) (𝟙 base)) := by
    change unitPoint ≫ (Scheme.Modules.pullback (𝟙 base)).map
        (0 : unitModule base ⟶ RealizationFamilies.Marked.freeModuleSheaf base 2) =
      (0 : ModulePoint (unitModule base) (𝟙 base)) ≫
        (Scheme.Modules.pullback (𝟙 base)).map
          (0 : unitModule base ⟶ RealizationFamilies.Marked.freeModuleSheaf base 2)
    rw [(Scheme.Modules.pullback (𝟙 base)).map_zero, comp_zero, comp_zero]
  exact unitPoint_ne_zero (h same)

end SHIGURE.PolynomialRealizations.SheafPolynomialBasicExamples
