import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextTerminals
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationDegreeExamples

/-! # Mixed polynomial comparisons on a two-sort theory

For the comparisons in Definition 8.5, a sort swap and scalar maps give
a commuting square over the integers. Changing one sign breaks the state
equation. The original square also admits reduction modulo two.
-/

open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialMixedTerminalExamples

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals SetTotalIsoExamples

/-- The existing Boolean theory has the original empty relation vocabulary. -/
instance booleanRelationEmpty : IsEmpty booleanTheory.signature.Rel :=
  inferInstanceAs (IsEmpty Empty)

/-- The existing Boolean theory has the original empty partial-operation vocabulary. -/
instance booleanPartialEmpty : IsEmpty booleanTheory.signature.Partial :=
  inferInstanceAs (IsEmpty Empty)

/-- The original two-sort quotient theory lies in the full polynomial
subcategory; its sort-swapping isomorphism is reused without a second theory. -/
def polynomialBooleanTheory : PolynomialTheory :=
  ⟨booleanTheory, inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩

/-- The original nonidentity sort swap is the same actual theory isomorphism
in the polynomial subcategory, with its previously proved quotient inverse. -/
def polynomialTheorySwap : polynomialBooleanTheory ≅ polynomialBooleanTheory :=
  ObjectProperty.isoMk _ theorySwap

/-- Independent rank-one natural carriers at both original sorts. There are
no primitive symbols in this existing theory; the state maps are still genuine
all-algebra linear families, rather than maps only on integer points. -/
def booleanNaturalModel (R : Type) [CommRing R] :
    NaturalModel R booleanTheory (fun _ => 1) :=
  ⟨{ total := fun f => nomatch f
     quantity := fun q => nomatch q }, fun _ _ _ l => nomatch l⟩

/-- The original independent natural model is an actual polynomial total object. -/
def booleanNaturalTotal (R : Type) [CommRing R] : TotalCategory (polynomialTotalSemantics R) :=
  ⟨polynomialBooleanTheory, ⟨fun _ => 1, booleanNaturalModel R⟩⟩

/-- Every original sort has the specified scalar linear map on every algebra,
retaining the original nonidentity sort map in its family type. -/
def scalarFamily {R : Type} [CommRing R] (i : Interpretation booleanTheory booleanTheory) (c : R) :
    NaturalLinearStateFamily R i.onSort (fun _ => 1) (fun _ => 1) :=
  fun _ => {
    app K _ _ := (algebraMap R K c) • (LinearMap.id :
      (ULift (Fin 1) → K) →ₗ[K] (ULift (Fin 1) → K))
    naturality f x j := by
      change f (algebraMap R _ c * x j) = algebraMap R _ c * f (x j)
      rw [map_mul, f.commutes] }

/-- Each scalar family preserves the original empty primitive vocabulary.
The input translation itself remains arbitrary, and may swap the two sorts. -/
def scalarChange {R : Type} [CommRing R] (i : Interpretation booleanTheory booleanTheory) (c : R) :
    NaturalLinearPrimitiveChange i (booleanNaturalModel R) (booleanNaturalModel R) :=
  ⟨scalarFamily i c, fun _ _ _ => {
    total f := nomatch f
    quantity q := nomatch q
    relation r := nomatch r
    partialDomain p := nomatch p
    partialValue p := nomatch p }⟩

/-- These actual mixed arrows retain their original scalar maps, interpreted
through the existing all-Hom correspondence of natural polynomial models. -/
def scalarTotalChange {R : Type} [CommRing R]
    (i : Interpretation booleanTheory booleanTheory) (c : R) :
    booleanNaturalTotal R ⟶ booleanNaturalTotal R :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation i),
    naturalChangeHomEquiv i (booleanNaturalModel R) (booleanNaturalModel R) (scalarChange i c)⟩

/-- A shared abstract two-step native equation is enough to compare the actual
polynomial total composites. Their common κ remains present and is cancelled
only after the native equation, avoiding concrete pseudofunctor expansion. -/
private theorem sameBase_square {J : Type u} [Category J]
    (F : TheorySemantics J) (T : J) (A : F.obj ⟨Opposite.op T⟩) (u v : T ⟶ T)
    (a h : A ⟶ (F.map u.op.toLoc).toFunctor.obj A)
    (b k : A ⟶ (F.map v.op.toLoc).toFunctor.obj A)
    (square : a ≫ (F.map u.op.toLoc).toFunctor.map k =
      h ≫ (F.map u.op.toLoc).toFunctor.map b) :
    let X : TotalCategory F := ⟨T, A⟩
    let mkU := fun f : A ⟶ (F.map u.op.toLoc).toFunctor.obj A =>
      (⟨u, f⟩ : X ⟶ X)
    let mkV := fun f : A ⟶ (F.map v.op.toLoc).toFunctor.obj A =>
      (⟨v, f⟩ : X ⟶ X)
    @CategoryStruct.comp (TotalCategory F) inferInstance X X X (mkU a) (mkV k) =
      @CategoryStruct.comp (TotalCategory F) inferInstance X X X (mkU h) (mkV b) := by
  let X : TotalCategory F := ⟨T, A⟩
  let mkU := fun f : A ⟶ (F.map u.op.toLoc).toFunctor.obj A =>
    (⟨u, f⟩ : X ⟶ X)
  let mkV := fun f : A ⟶ (F.map v.op.toLoc).toFunctor.obj A =>
    (⟨v, f⟩ : X ⟶ X)
  let compose := @CategoryStruct.comp (TotalCategory F) inferInstance X X X
  change compose (mkU a) (mkV k) = compose (mkU h) (mkV b)
  apply Pseudofunctor.CoGrothendieck.Hom.ext (compose (mkU a) (mkV k))
    (compose (mkU h) (mkV b)) rfl
  simp only [eqToHom_refl, Category.comp_id]
  change a ≫ ((F.map u.op.toLoc).toFunctor.map k ≫ _) =
    h ≫ ((F.map u.op.toLoc).toFunctor.map b ≫ _)
  rw [← Category.assoc, ← Category.assoc, square]

end SHIGURE.ConstrainedChanges.PolynomialMixedTerminalExamples

namespace SHIGURE.ConstrainedChanges.PolynomialMixedTerminalExamples

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals SetTotalIsoExamples

/-- Any original unit gives an actual native model isomorphism along the
nonidentity quotient sort swap. Both linear families are supplied explicitly. -/
def scalarSwapIso {R : Type} [CommRing R] (c : Rˣ) :
    (⟨fun _ => 1, booleanNaturalModel R⟩ : NaturalModels R booleanTheory) ≅
      ((polynomialTotalSemantics R).map polynomialTheorySwap.hom.op.toLoc).toFunctor.obj
        ⟨fun _ => 1, booleanNaturalModel R⟩ where
  hom := naturalChangeHomEquiv swapInterpretation (booleanNaturalModel R) (booleanNaturalModel R)
    (scalarChange swapInterpretation (c : R))
  inv := ⟨scalarFamily (Interpretation.identity booleanTheory) ((c⁻¹ : Rˣ) : R), fun _ _ _ => {
    total f := nomatch f
    quantity q := nomatch q
    relation r := nomatch r
    partialDomain p := nomatch p
    partialValue p := nomatch p }⟩
  hom_inv_id := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    funext j
    change algebraMap R K (↑(c⁻¹) : R) * (algebraMap R K (c : R) * x j) = x j
    rw [← mul_assoc, ← map_mul, c.inv_mul, map_one, one_mul]
  inv_hom_id := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    funext j
    change algebraMap R K (c : R) * (algebraMap R K (↑(c⁻¹) : R) * x j) = x j
    rw [← mul_assoc, ← map_mul, c.mul_inv, map_one, one_mul]

/-- Each endpoint has the original nonidentity theory isomorphism and its
independently specified native linear isomorphism. -/
def scalarEndpoint {R : Type} [CommRing R] (c : Rˣ) :
    TotalEndpointIso (polynomialTotalSemantics R) (booleanNaturalTotal R) (booleanNaturalTotal R) :=
  ⟨polynomialTheorySwap, scalarSwapIso c⟩

/-- The original scalar units give whole native-category isomorphisms
at identity theory as well, with explicitly constructed inverse families. -/
def scalarNativeIso {R : Type} [CommRing R] (c : Rˣ) :
    (⟨fun _ => 1, booleanNaturalModel R⟩ : NaturalModels R booleanTheory) ≅
      ⟨fun _ => 1, booleanNaturalModel R⟩ :=
  naturalModelCategoryIso {
    hom := scalarFamily (Interpretation.identity booleanTheory) (c : R)
    inv := scalarFamily (Interpretation.identity booleanTheory) (↑(c⁻¹) : R)
    hom_inv_id := by
      apply NaturalLinearStateFamily.ext
      intro K inst alg s x
      funext j
      change algebraMap R K (↑(c⁻¹) : R) * (algebraMap R K (c : R) * x j) = x j
      rw [← mul_assoc, ← map_mul, c.inv_mul, map_one, one_mul]
    inv_hom_id := by
      apply NaturalLinearStateFamily.ext
      intro K inst alg s x
      funext j
      change algebraMap R K (c : R) * (algebraMap R K (↑(c⁻¹) : R) * x j) = x j
      rw [← mul_assoc, ← map_mul, c.mul_inv, map_one, one_mul]
    total_comm _ _ _ f := nomatch f
    quantity_comm _ _ _ q := nomatch q }

/-- The target endpoint uses the actual native unit η of identity theory. -/
def scalarIdentityEndpoint {R : Type} [CommRing R] (c : Rˣ) :
    TotalEndpointIso (polynomialTotalSemantics R) (booleanNaturalTotal R) (booleanNaturalTotal R) where
  theoryIso := Iso.refl _
  stateIso := scalarNativeIso c ≪≫
    (polynomialCoefficientFamily.theoryUnit (CommRingCat.of R) polynomialBooleanTheory).app
      ⟨fun _ => 1, booleanNaturalModel R⟩

/-- Actual row composition reads the two original native carrier maps.
The category structure is the one stored in the owning polynomial row. -/
private theorem polynomialRow_comp_apply {R : Type} [CommRing R] (T : PolynomialTheory.{0})
    {A B C : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩}
    (f : A ⟶ B) (g : B ⟶ C)
    (K : Type) [CommRing K] [Algebra R K] (s : T.obj.signature.SortType)
    (x : Fin (A.1 s) → K) :
    (@CategoryStruct.comp ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩)
      ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩).str.toCategoryStruct A B C f g).val.app K s x =
      g.val.app K s (f.val.app K s x) := rfl

/-- Equality transport in the actual stored row reads only its prescribed
original rank cast, independently of the model's natural operation fields. -/
private theorem polynomialRow_eqToHom_apply {R : Type} [CommRing R] (T : PolynomialTheory.{0})
    {A B : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩} (same : A = B)
    (K : Type) [CommRing K] [Algebra R K] (s : T.obj.signature.SortType)
    (x : Fin (A.1 s) → K) :
    (@eqToHom ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩)
      ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩).str.toCategoryStruct A B same).val.app K s x =
      cast (congrArg (fun M : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩ =>
        Fin (M.1 s) → K) same) x := by
  cases same
  rfl

/-- The actual quotient sort-swap pullback reads the original state map
at the translated original sort, using the owning general pullback API. -/
private theorem swapPullback_apply {R : Type} [CommRing R]
    {A B : NaturalModels R booleanTheory} (f : A ⟶ B)
    (K : Type) [CommRing K] [Algebra R K] (s : Bool)
    (x : Fin (A.1 (Bool.not s)) → K) :
    (((polynomialTotalSemantics R).map polynomialTheorySwap.hom.op.toLoc).toFunctor.map f).val.app K s x =
      f.val.app K (Bool.not s) x := by
  change ((interpretationPullbackFunctor swapInterpretation).map f).val.app K s x = _
  exact interpretationPullbackFunctor_map_apply swapInterpretation f K s x

/-- The identity endpoint's original native unit η has the prescribed rank
cast and adds no scalar to the independently supplied original family. -/
private theorem scalarIdentityEndpoint_hom_apply {R : Type} [CommRing R] (c : Rˣ)
    (K : Type) [CommRing K] [Algebra R K] (s : Bool) (x : Fin 1 → K) :
    (scalarIdentityEndpoint c).stateIso.hom.val.app K s x =
      (scalarFamily (Interpretation.identity booleanTheory) (c : R)).app K s x := by
  simp only [scalarIdentityEndpoint, Iso.trans_hom, Iso.app_hom,
    polynomialCoefficientFamily_theoryUnit, eqToIso.hom, eqToHom_app,
    polynomialRow_comp_apply (R := R) polynomialBooleanTheory,
    polynomialRow_eqToHom_apply (R := R) polynomialBooleanTheory, cast_eq]
  rfl

/-- Equality of arrows in the actual stored polynomial row is detected
by all original carrier maps. Source and target arrows remain opaque variables. -/
private theorem polynomialRow_hom_ext {R : Type} [CommRing R] (T : PolynomialTheory.{0})
    {A B : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩} {f g : A ⟶ B}
    (values : ∀ (K : Type) [CommRing K] [Algebra R K] (s : T.obj.signature.SortType)
      (x : Fin (A.1 s) → K), f.val.app K s x = g.val.app K s x) : f = g := by
  apply Subtype.ext
  exact NaturalLinearStateFamily.ext values

/-- Construct the original two-step total square from its all-algebra
native point equation. The coefficient ring, theory, models, quotient arrows
and native maps are variables while the full Hom and common κ proof is checked. -/
private theorem polynomialRow_twoStepSquare {R : Type} [CommRing R]
    (T : PolynomialTheory.{0}) (A : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩)
    (u v : T ⟶ T)
    (a h : A ⟶ ((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.obj A)
    (b k : A ⟶ ((polynomialTotalSemantics R).map v.op.toLoc).toFunctor.obj A)
    (points : ∀ (K : Type) [CommRing K] [Algebra R K] (s : T.obj.signature.SortType)
      (x : Fin (A.1 s) → K),
      (((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.map k).val.app K s (a.val.app K s x) =
        (((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.map b).val.app K s (h.val.app K s x)) :
    let X : TotalCategory (polynomialTotalSemantics R) := ⟨T, A⟩
    @CategoryStruct.comp (TotalCategory (polynomialTotalSemantics R)) inferInstance X X X
      (⟨u,a⟩ : X ⟶ X) (⟨v,k⟩ : X ⟶ X) =
    @CategoryStruct.comp (TotalCategory (polynomialTotalSemantics R)) inferInstance X X X
      (⟨u,h⟩ : X ⟶ X) (⟨v,b⟩ : X ⟶ X) := by
  apply sameBase_square (polynomialTotalSemantics R) T A u v a h b k
  apply polynomialRow_hom_ext T
  intro K inst alg s x
  exact (polynomialRow_comp_apply T a
    (((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.map k) K s x).trans
      ((points K s x).trans (polynomialRow_comp_apply T h
        (((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.map b) K s x).symm)

/-- The same generic two-step result with the original four whole Hom
heads as its conclusion. Base equalities are eliminated while all arrows and
models are variables, so concrete applications never rebuild Hom records. -/
private theorem polynomialRow_wholeHomSquare {R : Type} [CommRing R]
    {X : TotalCategory (polynomialTotalSemantics R)} (a h b k : X ⟶ X)
    (sameSource : a.base = h.base) (sameTarget : k.base = b.base)
    (points : ∀ (K : Type) [CommRing K] [Algebra R K] (s : X.base.obj.signature.SortType)
      (x : Fin (X.fiber.1 s) → K),
      HEq ((((polynomialTotalSemantics R).map a.base.op.toLoc).toFunctor.map k.fiber).val.app K s
        (a.fiber.val.app K s x))
        ((((polynomialTotalSemantics R).map h.base.op.toLoc).toFunctor.map b.fiber).val.app K s
          (h.fiber.val.app K s x))) : a ≫ k = h ≫ b := by
  rcases X with ⟨T,A⟩
  rcases a with ⟨u,a⟩
  rcases h with ⟨u',h⟩
  rcases k with ⟨v,k⟩
  rcases b with ⟨v',b⟩
  change u = u' at sameSource
  change v = v' at sameTarget
  cases sameSource
  cases sameTarget
  apply polynomialRow_twoStepSquare T A u v a h b k
  intro K inst alg s x
  exact eq_of_heq (points K s x)

/-- The source negates and the target is identity, at their same original
rank-one endpoint carriers. The source theory comparison swaps the two original sorts. -/
def comparisons : TotalComparisonData (polynomialTotalSemantics ℤ)
    (booleanNaturalTotal ℤ) (booleanNaturalTotal ℤ) (booleanNaturalTotal ℤ) (booleanNaturalTotal ℤ) :=
  ⟨scalarEndpoint (-1), scalarIdentityEndpoint 1⟩

/-- The first independently given translation has the original identity state map. -/
def positiveChange := scalarTotalChange swapInterpretation (1 : ℤ)

/-- The second independently given translated change negates every original state. -/
def negativeChange := scalarTotalChange (Interpretation.identity booleanTheory) (-1 : ℤ)

/-- Keeping the identity theory translation but the wrong positive scalar
supplies an independent failure of the state equation. -/
def wrongNegativeChange := scalarTotalChange (Interpretation.identity booleanTheory) (1 : ℤ)

/-- Nonidentity theory comparison is established in the original quotient,
independently of the state square and of a choice of polynomial coordinates. -/
theorem theory_comparison_nonidentity : comparisons.source.theoryIso.hom ≠ 𝟙 polynomialBooleanTheory := by
  intro same
  exact theorySwap_nonidentity (congrArg (fun f : polynomialBooleanTheory ⟶ polynomialBooleanTheory => f.hom) same)

/-- The raw mixed theory equation relates the original swap and identity translations. -/
theorem theory_square : comparisons.TheorySquare positiveChange negativeChange := rfl

/-- The original all-algebra scalar point equation is stated using the
original endpoint and change projections. These opaque typed heads keep
concrete state-map reconstruction out of the whole total-square proof. -/
private theorem mixed_original_point_square
    (K : Type) [CommRing K] [Algebra ℤ K] (s : Bool) (x : Fin 1 → K) :
    (((polynomialTotalSemantics ℤ).map positiveChange.base.op.toLoc).toFunctor.map
      negativeChange.fiber).val.app K s (comparisons.source.stateIso.hom.val.app K s x) =
    (((polynomialTotalSemantics ℤ).map positiveChange.base.op.toLoc).toFunctor.map
      comparisons.target.stateIso.hom).val.app K s (positiveChange.fiber.val.app K s x) := by
  have left := swapPullback_apply (R := ℤ)
    (A := (⟨fun _ => 1, booleanNaturalModel ℤ⟩ : NaturalModels ℤ booleanTheory))
    (B := ((polynomialTotalSemantics ℤ).map (𝟙 polynomialBooleanTheory).op.toLoc).toFunctor.obj
      ⟨fun _ => 1, booleanNaturalModel ℤ⟩)
    negativeChange.fiber
    K s (comparisons.source.stateIso.hom.val.app K s x)
  have right := swapPullback_apply (R := ℤ)
    (A := (⟨fun _ => 1, booleanNaturalModel ℤ⟩ : NaturalModels ℤ booleanTheory))
    (B := ((polynomialTotalSemantics ℤ).map (𝟙 polynomialBooleanTheory).op.toLoc).toFunctor.obj
      ⟨fun _ => 1, booleanNaturalModel ℤ⟩)
    comparisons.target.stateIso.hom K s
    (positiveChange.fiber.val.app K s x)
  have endpoint := scalarIdentityEndpoint_hom_apply (1 : ℤˣ) K (Bool.not s)
    (positiveChange.fiber.val.app K s x)
  have scalar :
      negativeChange.fiber.val.app K (Bool.not s)
          (comparisons.source.stateIso.hom.val.app K s x) =
      (scalarFamily (Interpretation.identity booleanTheory) (1 : ℤ)).app K (Bool.not s)
        (positiveChange.fiber.val.app K s x) := by
    funext j
    change algebraMap ℤ K (-1) * (algebraMap ℤ K (-1) * x j) =
      algebraMap ℤ K 1 * (algebraMap ℤ K 1 * x j)
    simp only [map_neg, map_one, neg_mul, one_mul, neg_neg]
  exact left.trans (scalar.trans (endpoint.symm.trans right.symm))

/-- The original all-algebra native scalar equation produces the mixed total
square by the opaque generic constructor. The original endpoints and arrows
are passed by their own projections, with the same original common κ. -/
private theorem native_total_square :
    comparisons.source.toHom ≫ negativeChange = positiveChange ≫ comparisons.target.toHom :=
  polynomialRow_wholeHomSquare comparisons.source.toHom positiveChange
    comparisons.target.toHom negativeChange rfl rfl
    (fun K _ _ s x => heq_of_eq (mixed_original_point_square K s x))

/-- The actual E22 state equation, with both κ maps and the literal theory
transport, follows for the independently supplied polynomial changes. -/
theorem state_square : comparisons.StateSquare positiveChange negativeChange theory_square := by
  obtain ⟨q, square⟩ := (comparisons.square_iff positiveChange negativeChange).2 native_total_square
  exact square

/-- The mixed original component equations are consumed by E22's full arrow
comparison equivalence; no alternate change category or semantic image is used. -/
def mixedArrowComparison : Arrow.mk positiveChange ≅ Arrow.mk negativeChange :=
  polynomialArrowComparison comparisons positiveChange negativeChange theory_square
    ((polynomialStateSquare_iff_forall comparisons positiveChange negativeChange theory_square).1 state_square)

/-- The original prescribed rank equality is independent of module isomorphism,
and is retained when extracting the full source GL from its mixed theory endpoint. -/
def mixedSourceMatrices : PolynomialBasisFamily ℤ (fun _ : Bool => 1) :=
  polynomialEndpointMatrices comparisons.source rfl

/-- The two independent natural changes really differ on an original integer
state. This rules out replacing the negative translated map by the positive one. -/
private theorem changes_distinct : wrongNegativeChange ≠ negativeChange := by
  intro same
  have state := Pseudofunctor.CoGrothendieck.Hom.congr same
  simp only [eqToHom_refl, Category.comp_id] at state
  have value := congrArg
    (fun f : (⟨fun _ => 1, booleanNaturalModel ℤ⟩ : NaturalModels ℤ booleanTheory) ⟶
      ((polynomialTotalSemantics ℤ).map (𝟙 polynomialBooleanTheory).op.toLoc).toFunctor.obj
        ⟨fun _ => 1, booleanNaturalModel ℤ⟩ => f.val.app ℤ false (fun _ => 1) (0 : Fin 1)) state
  change algebraMap ℤ ℤ 1 * 1 = algebraMap ℤ ℤ (-1) * 1 at value
  norm_num at value

/-- Two original squares with the same invertible source endpoint determine
one target change. Total-arrow conversion and iso cancellation are checked
with arbitrary family, objects and arrows before any concrete model is supplied. -/
private theorem totalComparison_rightEdge_eq {J : Type u} [Category J]
    (F : TheorySemantics J) {X₀ X₁ Y₀ Y₁ : TotalCategory F}
    (d : TotalComparisonData F X₀ X₁ Y₀ Y₁) (h : X₀ ⟶ X₁) (k l : Y₀ ⟶ Y₁)
    (left : d.Square h k) (right : d.Square h l) : k = l :=
  (cancel_epi d.source.toIso.hom).1
    (((d.square_iff h k).1 left).trans (((d.square_iff h l).1 right).symm))

/-- The same original endpoint data reject the wrong translated state map;
the independent state equation is essential when the theory equation holds. -/
theorem no_wrong_state_square : ¬ comparisons.Square positiveChange wrongNegativeChange := by
  intro square
  apply changes_distinct
  exact totalComparison_rightEdge_eq (polynomialTotalSemantics ℤ) comparisons positiveChange
    wrongNegativeChange negativeChange square ⟨theory_square, state_square⟩

/-- The independent mixed fixture supplies all original E22 component data,
including the nonidentity source sort swap and the distinct target theory. -/
def originalMixedComparison :
    TotalComparison (polynomialTotalSemantics ℤ) positiveChange negativeChange :=
  ⟨comparisons, theory_square, state_square⟩

/-- The original nonflat reduction is an actual coefficient arrow used by
the whole polynomial family, rather than a pointwise matrix replacement. -/
def mixedReduction : CommRingCat.of ℤ ⟶ CommRingCat.of (ZMod 2) :=
  CommRingCat.ofHom NaturalInterpretationDegreeExamples.reductionRingHom

/-- The same nonidentity mixed comparison survives a nonflat coefficient
change through the actual CoGrothendieck functor. Its original α and β states
are coefficient-changed and followed by the owning nonidentity-theory χ. -/
def reducedMixedComparison := polynomialComparison_baseChange mixedReduction originalMixedComparison

/-- Actual coefficient transport preserves the original mixed whole square.
Both sides use total composition, so the equality consumes the original κ/χ
compatibility through the owning functor's map_comp law. -/
theorem reduced_mixed_square :
    (polynomialTotalCoefficientFunctor mixedReduction).map comparisons.source.toHom ≫
      (polynomialTotalCoefficientFunctor mixedReduction).map negativeChange =
    (polynomialTotalCoefficientFunctor mixedReduction).map positiveChange ≫
      (polynomialTotalCoefficientFunctor mixedReduction).map comparisons.target.toHom := by
  rw [← Functor.map_comp, ← Functor.map_comp, native_total_square]

end SHIGURE.ConstrainedChanges.PolynomialMixedTerminalExamples
