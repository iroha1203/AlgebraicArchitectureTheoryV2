import Formal.SHIGURE.Part3.ConstrainedChanges.RulePseudofunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.ConditionalChangePseudofunctor
import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory
import Mathlib.CategoryTheory.Equivalence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialEvaluationChart

/-! # Fixed identifications and evaluated change fibers

Construction 8.8, Corollary 8.9, and the subsequent comparison with
general maps of evaluation values.

## Implementation notes

Both fibers are genuine mathlib two-fiber products. The evaluation is
defined on the endpoint fiber, so requirements may depend on its chosen
identification. Strictification retains the original record in an
isomorphism-expanded presentation; it never assumes that the record
groupoid is closed under arbitrary endpoint replacements.
-/

universe u v u₁ v₁ u₂ v₂ u₃ v₃ u₄ u₅ b h

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

variable {C : Type u} [Groupoid.{v} C] {M : Type u₁} [Category.{v₁} M]

/-- Construction 8.8, second fiber: impose a genuine subfunctor of
set-valued evaluations, keeping its (necessarily unique) witness. -/
abbrev EvaluatedFiber {P : Type u₂} [Groupoid.{v₂} P] {E : Type u₃}
    (evaluation : P ⥤ Discrete E) (V : Set E) :=
  CategoricalPullback evaluation (Discrete.functor (fun e : V => Discrete.mk e.val))

/-- Equation (8.1), with evaluation allowed to depend on the fixed
endpoint identification. -/
abbrev ConditionalFiber (F : C ⥤ M) (a : M) {E : Type u₂}
    (evaluation : EndpointFiber F a ⥤ Discrete E) (V : Set E) :=
  EvaluatedFiber evaluation V

/-- Construction 8.8: a full independent solution is a record, an
endpoint identification, and a value in the specified evaluation subset. -/
@[simps!]
def conditionalFiberObj (F : C ⥤ M) (a : M) {E : Type u₂}
    (evaluation : EndpointFiber F a ⥤ Discrete E) (V : Set E)
    (c : C) (α : F.obj c ≅ a) (e : V)
    (he : (evaluation.obj (endpointFiberObj F a c α)).as = e.val) :
    ConditionalFiber F a evaluation V :=
  { fst := endpointFiberObj F a c α
    snd := ⟨e⟩
    iso := eqToIso (congrArg Discrete.mk he) }

/-- Equation (8.1): the evaluation witness is determined uniquely by
the record and its fixed identification because `V` is a subset. -/
theorem conditionalFiber_value_unique (F : C ⥤ M) (a : M) {E : Type u₂}
    (evaluation : EndpointFiber F a ⥤ Discrete E) (V : Set E)
    (x y : ConditionalFiber F a evaluation V) (h : x.fst = y.fst) :
    x.snd.as = y.snd.as := by
  apply Subtype.ext
  exact (Discrete.eq_of_hom x.iso.hom).symm.trans
    ((congrArg (fun t => (evaluation.obj t).as) h).trans (Discrete.eq_of_hom y.iso.hom))

/-- Equation (8.1), comparison clause: the fixed identification and
the evaluation witness are both preserved. -/
theorem conditionalFiber_comparison (F : C ⥤ M) (a : M) {E : Type u₂}
    (evaluation : EndpointFiber F a ⥤ Discrete E) (V : Set E)
    {x y : ConditionalFiber F a evaluation V} (f : x ⟶ y) :
    F.map f.fst.fst ≫ y.fst.iso.hom = x.fst.iso.hom ∧ x.snd.as = y.snd.as := by
  exact ⟨endpointFiber_hom_condition F a f.fst, Discrete.eq_of_hom f.snd⟩

/-- Construction 8.8's identification-independent special case. -/
def endpointEvaluation (F : C ⥤ M) (a : M) {E : Type u₂}
    (evaluation : C ⥤ Discrete E) : EndpointFiber F a ⥤ Discrete E :=
  CategoricalPullback.π₁ _ _ ⋙ evaluation

/-- Construction 8.8's isomorphism-expanded presentation. The original
record and all its witnesses remain as the first component. -/
abbrev IsoExpanded {D : Type u₂} [Groupoid.{v₂} D] (Φ : C ⥤ D) :=
  CategoricalPullback Φ (𝟭 D)

/-- The original presentation embeds with the identity comparison. -/
@[simps!]
def expandRecords {D : Type u₂} [Groupoid.{v₂} D] (Φ : C ⥤ D) : C ⥤ IsoExpanded Φ where
  obj c := ⟨c, Φ.obj c, Iso.refl _⟩
  map f := ⟨f, Φ.map f, by simp⟩
  map_id := by intros; apply CategoricalPullback.hom_ext <;> simp
  map_comp := by intros; apply CategoricalPullback.hom_ext <;> simp

/-- Construction 8.8: the added actual change has no independent choice
of comparison once the original-record comparison is specified. -/
theorem isoExpanded_comparison_determined {D : Type u₂} [Groupoid.{v₂} D]
    (Φ : C ⥤ D) {x y : IsoExpanded Φ} (f : x ⟶ y) :
    f.snd = x.iso.inv ≫ Φ.map f.fst ≫ y.iso.hom := by
  have eq := f.w
  dsimp at eq
  rw [eq, Iso.inv_hom_id_assoc]

/-- The isomorphism expansion is equivalent to the original record
groupoid without discarding its witness data. -/
def isoExpandedEquivalence {D : Type u₂} [Groupoid.{v₂} D] (Φ : C ⥤ D) :
    IsoExpanded Φ ≌ C where
  functor := CategoricalPullback.π₁ _ _
  inverse := expandRecords Φ
  unitIso := NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (Iso.refl x.fst) x.iso.symm (by simp))
    (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · simp
      · dsimp [expandRecords]
        simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
          congrArg (fun t => t ≫ y.iso.inv) (isoExpanded_comparison_determined Φ f))
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp)
  functor_unitIso_comp := by intros; simp

/-- Index for Construction 8.8. Choosing which end to fix lets both fibers use the same evaluation
and comparison conditions. -/
inductive EndpointChoice
  | source
  | target

/-- Endpoint projection for Construction 8.8. The choice selects the corresponding component of each
comparison square from Construction 7.4. -/
def EndpointChoice.functor (p : EndpointChoice) (A : Type u₂) [Category.{v₂} A] :
    ChangeGroupoid A ⥤ ModelGroupoid A :=
  match p with
  | .source => SHIGURE.SemanticChanges.source A
  | .target => SHIGURE.SemanticChanges.target A

/-- The fixed endpoint of an admissible record is read through its
forgetful functor to the actual change groupoid. -/
abbrev RecordEndpointFiber {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A) :=
  EndpointFiber (Φ ⋙ p.functor A) a

/-- The expanded fiber reads its endpoint from the added actual change. -/
abbrev ExpandedEndpointFiber {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A) :=
  EndpointFiber (CategoricalPullback.π₂ Φ (𝟭 _) ⋙ p.functor A) a

/-- Corollary 8.9, first stage: return the fixed identification through
the retained record's comparison to its actual change. -/
@[simps!]
def collapseExpandedFiber {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A) :
    ExpandedEndpointFiber Φ p a ⥤ RecordEndpointFiber Φ p a where
  obj x := ⟨x.fst.fst, x.snd, (p.functor A).mapIso x.fst.iso ≪≫ x.iso⟩
  map f := ⟨f.fst.fst, f.snd, by
    have hw := f.fst.w
    have outer := endpointFiber_hom_condition _ a f
    dsimp at hw outer ⊢
    rw [← Category.assoc, ← Functor.map_comp, hw, Functor.map_comp, Category.assoc, outer]
    simp⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl

/-- Expansion functor for Construction 8.8. Pairing a record with its own underlying change gives
the reverse comparison on fibers while retaining the endpoint mark. -/
@[simps!]
def expandEndpointFiber {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A) :
    RecordEndpointFiber Φ p a ⥤ ExpandedEndpointFiber Φ p a where
  obj x := ⟨(expandRecords Φ).obj x.fst, x.snd, x.iso⟩
  map f := ⟨(expandRecords Φ).map f.fst, f.snd, by exact f.w⟩
  map_id := by intros; apply CategoricalPullback.hom_ext <;> simp
  map_comp := by intros; apply CategoricalPullback.hom_ext <;> simp

/-- Corollary 8.9, first stage, with all comparison morphisms recovered. -/
def expandedEndpointEquivalence {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A) :
    ExpandedEndpointFiber Φ p a ≌ RecordEndpointFiber Φ p a where
  functor := collapseExpandedFiber Φ p a
  inverse := expandEndpointFiber Φ p a
  unitIso := NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso
      (CategoricalPullback.mkIso (Iso.refl _) x.fst.iso.symm (by simp [expandEndpointFiber, collapseExpandedFiber, expandRecords]))
      (Iso.refl _) (by simp [collapseExpandedFiber, expandEndpointFiber, expandRecords])) (by
        intro x y f
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · simp
          · dsimp [collapseExpandedFiber, expandEndpointFiber, expandRecords]
            simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
              congrArg (fun t => t ≫ y.fst.iso.inv) (isoExpanded_comparison_determined Φ f.fst)
        · apply Subsingleton.elim)
  counitIso := NatIso.ofComponents
    (fun _ => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by simp [collapseExpandedFiber, expandEndpointFiber, expandRecords])) (by intros; apply CategoricalPullback.hom_ext <;> simp)
  functor_unitIso_comp := by intros; apply CategoricalPullback.hom_ext <;> simp

/-- The pulled-back evaluation of Construction 8.8. It reads the same
record and the composite fixed identification, retaining all witnesses. -/
def expandedEvaluation {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A)
    {E : Type u₃} (evaluation : RecordEndpointFiber Φ p a ⥤ Discrete E) :
    ExpandedEndpointFiber Φ p a ⥤ Discrete E :=
  collapseExpandedFiber Φ p a ⋙ evaluation

/-- The strict fixed-identification condition of Corollary 8.9. -/
def StrictEndpointProperty (F : C ⥤ M) (a : M) : ObjectProperty (EndpointFiber F a) :=
  fun x => ∃ h : F.obj x.fst = a, x.iso = eqToIso h

/-- Strictly fixed endpoints are the full subgroupoid with identity
fixed identification; its comparison equation forces endpoint identity. -/
abbrev StrictEndpointFiber (F : C ⥤ M) (a : M) :=
  (StrictEndpointProperty F a).FullSubcategory

/-- Corollary 8.9, second stage: replace the selected endpoint of the
actual arrow. The admissible record itself is not modified. -/
def strictifyChange {A : Type u₂} [Category.{v₂} A]
    (p : EndpointChoice) (a : ModelGroupoid A)
    (b : EndpointFiber (p.functor A) a) : ChangeGroupoid A :=
  match p with
  | .source => ⟨Arrow.mk (b.iso.hom.iso.inv ≫ b.fst.of.hom)⟩
  | .target => ⟨Arrow.mk (b.fst.of.hom ≫ b.iso.hom.iso.hom)⟩

/-- API: the replacement arrow has literally the specified endpoint. -/
theorem strictifyChange_endpoint {A : Type u₂} [Category.{v₂} A]
    (p : EndpointChoice) (a : ModelGroupoid A)
    (b : EndpointFiber (p.functor A) a) :
    (p.functor A).obj (strictifyChange p a b) = a := by
  cases p <;> rfl

/-- The comparison from an arrow to its endpoint replacement. -/
def strictifyChangeIso {A : Type u₂} [Category.{v₂} A]
    (p : EndpointChoice) (a : ModelGroupoid A)
    (b : EndpointFiber (p.functor A) a) : b.fst ≅ strictifyChange p a b :=
  match p with
  | .source => Core.isoMk (Arrow.isoMk b.iso.hom.iso (Iso.refl _) (by simp [strictifyChange]))
  | .target => Core.isoMk (Arrow.isoMk (Iso.refl _) b.iso.hom.iso (by simp [strictifyChange]))

/-- The endpoint component of the replacement comparison is exactly
the given fixed identification, not an independently chosen isomorphism. -/
theorem strictifyChangeIso_endpoint {A : Type u₂} [Category.{v₂} A]
    (p : EndpointChoice) (a : ModelGroupoid A)
    (b : EndpointFiber (p.functor A) a) :
    (p.functor A).mapIso (strictifyChangeIso p a b) ≪≫
      eqToIso (strictifyChange_endpoint p a b) = b.iso := by
  cases p <;> apply Iso.ext <;> apply Core.hom_ext <;> simp [EndpointChoice.functor,
    strictifyChangeIso, source, target]

/-- The underlying arrow and fixed identification of an expanded record. -/
def expandedActualFiber {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A)
    (x : ExpandedEndpointFiber Φ p a) : EndpointFiber (p.functor A) a :=
  ⟨x.fst.snd, x.snd, x.iso⟩

/-- Corollary 8.9: the strict representative retains the original
record in its first component and updates only the actual arrow. -/
def strictifyExpandedObj {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A)
    (x : ExpandedEndpointFiber Φ p a) :
    StrictEndpointFiber (CategoricalPullback.π₂ Φ (𝟭 _) ⋙ p.functor A) a :=
  let b := expandedActualFiber Φ p a x
  let h := strictifyChange_endpoint p a b
  ⟨⟨⟨x.fst.fst, strictifyChange p a b, x.fst.iso ≪≫ strictifyChangeIso p a b⟩,
      x.snd, eqToIso h⟩, ⟨h, rfl⟩⟩

/-- The retained record, including every selected witness, is unchanged
by the strictification construction of Corollary 8.9. -/
theorem strictifyExpandedObj_record {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A)
    (x : ExpandedEndpointFiber Φ p a) :
    (strictifyExpandedObj Φ p a x).obj.fst.fst = x.fst.fst := rfl

/-- Comparison from an expanded object to its strict representative. -/
def strictifyExpandedIso {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A)
    (x : ExpandedEndpointFiber Φ p a) :
    x ≅ (strictifyExpandedObj Φ p a x).obj :=
  CategoricalPullback.mkIso
    (CategoricalPullback.mkIso (Iso.refl _)
      (strictifyChangeIso p a (expandedActualFiber Φ p a x)) (by simp [strictifyExpandedObj]))
    (Iso.refl _) (by
      simpa [strictifyExpandedObj] using congrArg Iso.hom
        (strictifyChangeIso_endpoint p a (expandedActualFiber Φ p a x)))

/-- Strictification acts on comparisons by conjugating with the actual
replacement comparisons, as in the proof of Corollary 8.9. -/
def strictifyExpandedFunctor {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A) :
    ExpandedEndpointFiber Φ p a ⥤
      StrictEndpointFiber (CategoricalPullback.π₂ Φ (𝟭 _) ⋙ p.functor A) a where
  obj := strictifyExpandedObj Φ p a
  map {x y} f := ObjectProperty.homMk
    ((strictifyExpandedIso Φ p a x).inv ≫ f ≫ (strictifyExpandedIso Φ p a y).hom)
  map_id := by intro x; apply ObjectProperty.hom_ext; simp
  map_comp := by intros; apply ObjectProperty.hom_ext; simp [Category.assoc]

/-- Strictification computes its target by replacing the displayed change. -/
@[simp] theorem strictifyExpandedFunctor_obj {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A)
    (x : ExpandedEndpointFiber Φ p a) :
    (strictifyExpandedFunctor Φ p a).obj x = strictifyExpandedObj Φ p a x := rfl

/-- The underlying map conjugates by the endpoint replacement at each end. -/
@[simp] theorem strictifyExpandedFunctor_map_hom {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A)
    {x y : ExpandedEndpointFiber Φ p a} (f : x ⟶ y) :
    ((strictifyExpandedFunctor Φ p a).map f).hom =
      (strictifyExpandedIso Φ p a x).inv ≫ f ≫ (strictifyExpandedIso Φ p a y).hom := rfl

/-- Corollary 8.9: strictification is an equivalence after expansion,
without requiring endpoint transport inside the original record groupoid. -/
theorem strictifyExpandedFunctor_isEquivalence {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A) :
    (strictifyExpandedFunctor Φ p a).IsEquivalence := by
  let J := (StrictEndpointProperty (CategoricalPullback.π₂ Φ (𝟭 _) ⋙ p.functor A) a).ι
  let K := strictifyExpandedFunctor Φ p a
  haveI : J.EssSurj := ⟨fun x => ⟨strictifyExpandedObj Φ p a x, ⟨(strictifyExpandedIso Φ p a x).symm⟩⟩⟩
  haveI : J.IsEquivalence := {}
  let cmp : 𝟭 _ ≅ K ⋙ J := NatIso.ofComponents (strictifyExpandedIso Φ p a) (by
    intro x y f
    dsimp [K, J, strictifyExpandedFunctor]
    simp)
  haveI : (K ⋙ J).IsEquivalence := Functor.isEquivalence_of_iso cmp
  exact Functor.isEquivalence_of_comp_right K J

/-- Corollary 8.9 with the evaluation condition: strictification preserves
the value pulled back from the original fixed-identification fiber. -/
theorem strictifyExpanded_evaluation {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A)
    {E : Type u₃} (evaluation : RecordEndpointFiber Φ p a ⥤ Discrete E)
    (x : ExpandedEndpointFiber Φ p a) :
    (expandedEvaluation Φ p a evaluation).obj (strictifyExpandedObj Φ p a x).obj =
      (expandedEvaluation Φ p a evaluation).obj x := by
  exact Discrete.ext (Discrete.eq_of_hom
    ((expandedEvaluation Φ p a evaluation).map (strictifyExpandedIso Φ p a x).inv))

/-- Changing the left-hand category by an equivalence, with its leg given
by strict precomposition, preserves the actual two-fiber product. -/
private def changeLeft {X Y Z T : Type*} [Category* X] [Category* Y] [Category* Z] [Category* T]
    (L : X ⥤ Y) (F : Y ⥤ Z) (G : T ⥤ Z) :
    CategoricalPullback (L ⋙ F) G ⥤ CategoricalPullback F G where
  obj x := ⟨L.obj x.fst, x.snd, x.iso⟩
  map f := ⟨L.map f.fst, f.snd, f.w⟩
  map_id _ := CategoricalPullback.hom_ext (L.map_id _) rfl
  map_comp f g := CategoricalPullback.hom_ext (L.map_comp f.fst g.fst) rfl

/-- Full faithfulness lifts record comparisons and essential surjectivity
transports the specified gluing comparison along a representative. -/
private theorem changeLeft_isEquivalence {X Y Z T : Type*}
    [Category* X] [Category* Y] [Category* Z] [Category* T]
    (L : X ⥤ Y) (F : Y ⥤ Z) (G : T ⥤ Z) [L.IsEquivalence] :
    (changeLeft L F G).IsEquivalence where
  faithful := ⟨fun {x y} {f g} h => by
    have hf := congrArg (fun t : (changeLeft L F G).obj x ⟶ (changeLeft L F G).obj y => t.fst) h
    have hs := congrArg (fun t : (changeLeft L F G).obj x ⟶ (changeLeft L F G).obj y => t.snd) h
    exact CategoricalPullback.hom_ext (L.map_injective hf) hs⟩
  full := ⟨fun {x y} f => by
    refine ⟨⟨L.preimage f.fst, f.snd, ?_⟩, CategoricalPullback.hom_ext (L.map_preimage _) rfl⟩
    simpa only [Functor.comp_map, Functor.map_preimage] using f.w⟩
  essSurj := ⟨fun y => by
    let i := L.objObjPreimageIso y.fst
    refine ⟨⟨L.objPreimage y.fst, y.snd, F.mapIso i ≪≫ y.iso⟩,
      ⟨CategoricalPullback.mkIso i (Iso.refl _) ?_⟩⟩
    simp [changeLeft]⟩

/-- Corollary 8.9: every evaluation subset is preserved by the same
strictification, so it restricts to an equivalence of conditional groupoids. -/
theorem conditional_strictification_equivalence {A : Type u₂} [Category.{v₂} A]
    (Φ : C ⥤ ChangeGroupoid A) (p : EndpointChoice) (a : ModelGroupoid A)
    {E : Type u₃} (evaluation : RecordEndpointFiber Φ p a ⥤ Discrete E) (V : Set E) :
    Nonempty (EvaluatedFiber evaluation V ≌
      EvaluatedFiber
        ((StrictEndpointProperty
          (CategoricalPullback.π₂ Φ (𝟭 _) ⋙ p.functor A) a).ι ⋙
            expandedEvaluation Φ p a evaluation) V) := by
  let J := (StrictEndpointProperty (CategoricalPullback.π₂ Φ (𝟭 _) ⋙ p.functor A) a).ι
  let L := J ⋙ collapseExpandedFiber Φ p a
  haveI : J.EssSurj := ⟨fun x => ⟨strictifyExpandedObj Φ p a x, ⟨(strictifyExpandedIso Φ p a x).symm⟩⟩⟩
  haveI : J.IsEquivalence := {}
  haveI : (collapseExpandedFiber Φ p a).IsEquivalence :=
    (expandedEndpointEquivalence Φ p a).isEquivalence_functor
  let K := changeLeft L evaluation (Discrete.functor (fun e : V => Discrete.mk e.val))
  haveI : K.IsEquivalence := changeLeft_isEquivalence _ _ _
  exact ⟨K.asEquivalence.symm⟩

section CandidateRecovery

variable {P : Type u₂} [Groupoid.{v₂} P] (e : P ≌ C)
  (F : C ⥤ M) (a : M)

/-- The candidate-to-semantic comparison on fixed fibers induced by a
proved polynomial evaluation equivalence (Theorem 8.6). -/
def candidateEndpointComparison :
    EndpointFiber (e.functor ⋙ F) a ⥤ EndpointFiber F a where
  obj x := ⟨e.functor.obj x.fst, x.snd, x.iso⟩
  map f := ⟨e.functor.map f.fst, f.snd, by exact f.w⟩
  map_id := by intros; apply CategoricalPullback.hom_ext <;> simp
  map_comp := by intros; apply CategoricalPullback.hom_ext <;> simp

/-- Corollary 8.9: all candidates with the same fixed identification
and evaluation condition recover every semantic object and comparison.
The input equivalence is Theorem 8.6, not a new completeness premise. -/
theorem candidateConditionalComparison_isEquivalence {E : Type u₃}
    (evaluation : EndpointFiber F a ⥤ Discrete E) (V : Set E) :
    (pullbackMap (candidateEndpointComparison e F a) (𝟭 (Discrete E))
      (𝟭 (Discrete V)) (Iso.refl _) (Iso.refl _) :
        EvaluatedFiber (candidateEndpointComparison e F a ⋙ evaluation) V ⥤
          EvaluatedFiber evaluation V).IsEquivalence := by
  let L := candidateEndpointComparison e F a
  haveI : L.IsEquivalence := changeLeft_isEquivalence e.functor F ((Functor.const _).obj a)
  let G := Discrete.functor (fun x : V => Discrete.mk x.val)
  haveI := changeLeft_isEquivalence L evaluation G
  apply Functor.isEquivalence_of_iso (F := changeLeft L evaluation G)
  refine NatIso.ofComponents (fun x => ?_) ?_
  · refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    simp [L, changeLeft, pullbackMap]
  · intros; apply CategoricalPullback.hom_ext <;> simp [L, changeLeft, pullbackMap]

end CandidateRecovery

section NaturalTransport

variable {C' : Type u₂} [Groupoid.{v₂} C'] {M' : Type u₃} [Category.{v₃} M']

/-- Endpoint-fiber transport inserts the given endpoint comparison and
the specified transport of the fixed realization. -/
def endpointFiberMap {F : C ⥤ M} {F' : C' ⥤ M'}
    (L : C ⥤ C') (B : M ⥤ M') (e : L ⋙ F' ≅ F ⋙ B)
    (a : M) (a' : M') (δ : B.obj a ≅ a') :
    EndpointFiber F a ⥤ EndpointFiber F' a' where
  obj x := ⟨L.obj x.fst, x.snd, e.app x.fst ≪≫ B.mapIso x.iso ≪≫ δ⟩
  map f := ⟨L.map f.fst, f.snd, by
    have hn := e.hom.naturality f.fst
    dsimp at hn ⊢
    simp only [Category.assoc]
    rw [reassoc_of% hn, ← B.map_comp_assoc, endpointFiber_hom_condition F a f]
    simp⟩
  map_id := by intros; apply CategoricalPullback.hom_ext <;> simp
  map_comp := by intros; apply CategoricalPullback.hom_ext <;> simp

/-- Coefficient and declaration transports of Construction 8.8 preserve
the identification-dependent evaluation condition whenever the specified
primitive evaluation square commutes. -/
def conditionalFiberMap {F : C ⥤ M} {F' : C' ⥤ M'}
    (L : C ⥤ C') (B : M ⥤ M') (e : L ⋙ F' ≅ F ⋙ B)
    (a : M) (a' : M') (δ : B.obj a ≅ a')
    {E : Type u₄} {E' : Type u₅} (q : E → E') (V : Set E) (V' : Set E')
    (hq : ∀ x, x ∈ V → q x ∈ V')
    (evaluation : EndpointFiber F a ⥤ Discrete E)
    (evaluation' : EndpointFiber F' a' ⥤ Discrete E')
    (natural : endpointFiberMap L B e a a' δ ⋙ evaluation' ≅
      evaluation ⋙ Discrete.functor (fun x : E => Discrete.mk (q x))) :
    ConditionalFiber F a evaluation V ⥤ ConditionalFiber F' a' evaluation' V' :=
  pullbackMap (endpointFiberMap L B e a a' δ)
    (Discrete.functor (fun x : E => Discrete.mk (q x)))
    (Discrete.functor (fun x : V => Discrete.mk (⟨q x.val, hq x.val x.property⟩ : V')))
    natural (Iso.refl _)

end NaturalTransport

end SHIGURE.ConstrainedChanges
