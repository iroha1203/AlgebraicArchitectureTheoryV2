import Formal.SHIGURE.Part3.SemanticChanges.OperationWordExamples
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerve
import Formal.SHIGURE.Part1.FixedModels

/-! # Example 7.3 in the native model and total change categories

## Implementation notes

The state and scalar sorts are distinct. The scalar sort supplies both the
fixed external parameters and the readout values. Parameters are arguments
of native operations, rather than names of edges as in `Ledger.split`.
The comparison theorems below identify the two presentations at each fixed
parameter. Compaction translates to the state variable, the native term
for the empty operation word.

Example 7.3 specifies operations and their values, without declaring any
required Law sequents. Accordingly both theories have an empty required
Law family; no extra action or ring Laws are imposed on their models.
The ambient commutative ring is used to construct these particular models.
The scalar reduct is fixed using the existing `FixedModel` category.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.Ledger

/-- Example 7.3: the variable ledger state and its fixed scalar values. -/
inductive NativeSort (R : Type u) : Type u where
  | state
  | scalar

/-- The split ledger's two update symbols, with scalar arguments. -/
inductive NativeSplitOperation (R : Type u) : Type u where
  | apply
  | compact

/-- The atomic ledger's single update symbol, with a scalar argument. -/
inductive NativeAtomicOperation (R : Type u) : Type u where
  | apply

/-- The common marked quantity is the public `read`. -/
inductive NativeQuantity (R : Type u) : Type u where
  | read

/-- The single fixed scalar sort, kept universe-compatible with the ring. -/
inductive NativeScalarSort (R : Type u) : Type u where
  | scalar

variable (R : Type u)

/-- Example 7.3's native split vocabulary; relation and partial symbols are absent. -/
def nativeSplitSignature : Signature.{u} where
  SortType := NativeSort R
  Total := NativeSplitOperation R
  Rel := PEmpty
  Partial := PEmpty
  Quantity := NativeQuantity R
  totalArity _ := ⟨[.state, .scalar], .state⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity _ := ⟨[.state], .scalar⟩

/-- Example 7.3's native atomic vocabulary, sharing the same sort names. -/
def nativeAtomicSignature : Signature.{u} where
  SortType := NativeSort R
  Total := NativeAtomicOperation R
  Rel := PEmpty
  Partial := PEmpty
  Quantity := NativeQuantity R
  totalArity _ := ⟨[.state, .scalar], .state⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity _ := ⟨[.state], .scalar⟩

/-- The displayed split vocabulary has no additional required Law sequents. -/
def nativeSplitTheory : Theory.{u} :=
  ⟨nativeSplitSignature R, PEmpty, fun n => nomatch n⟩

/-- The displayed atomic vocabulary has no additional required Law sequents. -/
def nativeAtomicTheory : Theory.{u} :=
  ⟨nativeAtomicSignature R, PEmpty, fun n => nomatch n⟩

/-- `apply` and `read` keep their symbols; `compact` becomes the empty word. -/
def nativeTranslation : Translation (nativeSplitSignature R) (nativeAtomicSignature R) id where
  operation op := match op with
    | .total .apply => (Translation.identity (nativeAtomicSignature R)).operation (.total .apply)
    | .total .compact => .var .here
    | .quantity .read =>
      (Translation.identity (nativeAtomicSignature R)).operation (.quantity .read)
    | .partialOp p => nomatch p
  relation r := nomatch r
  partialDomain p := nomatch p

/-- Native variable terms are total by equality reflexivity and existential introduction. -/
private def variableDefined {T : Theory.{u}} {Γ : List T.signature.SortType}
    {s : T.signature.SortType} (i : Var Γ s) :
    Derivation T .truth (Term.var i).defined :=
  .cut (.eqRefl i) (.existsIntro (Term.var i).graph i)

/-- The actual Definition 1.9 interpretation includes the totality derivations. -/
def nativeInterpretation : Interpretation (nativeSplitTheory R) (nativeAtomicTheory R) where
  onSort := id
  translation := nativeTranslation R
  total f := match f with
    | .apply => (Interpretation.identity (nativeAtomicTheory R)).total .apply
    | .compact => variableDefined .here
  quantity q := match q with
    | .read => (Interpretation.identity (nativeAtomicTheory R)).quantity .read
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves n := nomatch n

/-- The native compaction term is precisely the state variable on the two inputs. -/
theorem nativeTranslation_compact :
    (nativeTranslation R).operation (.total .compact) = .var .here := rfl

variable [CommRing R]

/-- Example 7.3: the split operations and observation on the actual native carriers. -/
def nativeSplitStructure (lam μ : R) : Structure (nativeSplitSignature R) where
  carrier s := match s with
    | .state => R × R
    | .scalar => R
  total f xs := match f with
    | .apply =>
      ((xs .here).1 + lam * xs (.there .here),
        (xs .here).2 + (1 - lam) * xs (.there .here))
    | .compact =>
      ((xs .here).1 + μ * xs (.there .here),
        (xs .here).2 - μ * xs (.there .here))
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity _ xs := (xs .here).1 + (xs .here).2

/-- Example 7.3: the atomic native carrier, operation and readout. -/
def nativeAtomicStructure : Structure (nativeAtomicSignature R) where
  carrier _ := R
  total _ xs := xs .here + xs (.there .here)
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity _ xs := xs .here

/-- The split structure satisfies exactly the required Law family specified in Example 7.3. -/
theorem nativeSplitStructure_models (lam μ : R) :
    (nativeSplitTheory R).Holds (nativeSplitStructure R lam μ) := fun n => nomatch n

/-- The atomic structure satisfies the same empty required Law family. -/
theorem nativeAtomicStructure_models :
    (nativeAtomicTheory R).Holds (nativeAtomicStructure R) := fun n => nomatch n

/-- The split ledger is an actual Part 1 model. -/
def nativeSplitModel (lam μ : R) : Model (nativeSplitTheory R) :=
  ⟨nativeSplitStructure R lam μ, nativeSplitStructure_models R lam μ⟩

/-- The atomic ledger is an actual Part 1 model. -/
def nativeAtomicModel : Model (nativeAtomicTheory R) :=
  ⟨nativeAtomicStructure R, nativeAtomicStructure_models R⟩

/-- The native apply term in the pullback uses both the supplied state and
the original scalar argument. -/
private theorem pullback_apply_value
    (xs : Assignment (fun _ : NativeSort R => R) [.state, .scalar]) :
    ((nativeInterpretation R).pullbackModel (nativeAtomicModel R)).obj.total .apply xs =
      xs .here + xs (.there .here) := by
  let B := nativeAtomicModel R
  apply (((nativeInterpretation R).pullbackModel B).obj.graph_total_iff _ _ _).mp
  apply ((nativeInterpretation R).pullback_graph_iff B.obj B.property (.total .apply) xs _).mpr
  refine ⟨xs, ?_, (B.obj.graph_total_iff .apply xs _).mpr rfl⟩
  intro t i
  exact Assignment.mapSorts_apply (X := fun _ : NativeSort R => R) id xs i

/-- The empty word evaluates to the state coordinate for every scalar argument. -/
private theorem pullback_compact_value
    (xs : Assignment (fun _ : NativeSort R => R) [.state, .scalar]) :
    ((nativeInterpretation R).pullbackModel (nativeAtomicModel R)).obj.total .compact xs = xs .here := by
  let B := nativeAtomicModel R
  apply (((nativeInterpretation R).pullbackModel B).obj.graph_total_iff _ _ _).mp
  apply ((nativeInterpretation R).pullback_graph_iff B.obj B.property (.total .compact) xs _).mpr
  exact Assignment.mapSorts_apply (X := fun _ : NativeSort R => R) id xs
    (.here : Var [.state, .scalar] NativeSort.state)

/-- The translated read symbol evaluates on the same state coordinate. -/
private theorem pullback_read_value
    (xs : Assignment (fun _ : NativeSort R => R) [.state]) :
    ((nativeInterpretation R).pullbackModel (nativeAtomicModel R)).obj.quantity .read xs = xs .here := by
  let B := nativeAtomicModel R
  apply (((nativeInterpretation R).pullbackModel B).obj.graph_quantity_iff _ _ _).mp
  apply ((nativeInterpretation R).pullback_graph_iff B.obj B.property (.quantity .read) xs _).mpr
  refine ⟨xs, ?_, (B.obj.graph_quantity_iff .read xs _).mpr rfl⟩
  intro t i
  exact Assignment.mapSorts_apply (X := fun _ : NativeSort R => R) id xs i

/-- The source-sort map sums the state and fixes every scalar parameter and read value. -/
noncomputable def nativeStateMap (lam μ : R) :
    StructureMap (nativeSplitModel R lam μ).obj
      ((nativeInterpretation R).pullbackModel (nativeAtomicModel R)).obj where
  onSort s := match s with
    | .state => (projection R lam μ).mapState SplitSort.state
    | .scalar => parameterMap R
  total_comm f xs := by
    cases f with
    | apply =>
      rw [pullback_apply_value R]
      exact (projection_forward R lam μ (s := SplitSort.state) (t := SplitSort.state)
        (.apply (xs (.there .here))) (xs .here) trivial).choose_spec
    | compact =>
      rw [pullback_compact_value R]
      exact (projection_forward R lam μ (s := SplitSort.state) (t := SplitSort.state)
        (.compact (xs (.there .here))) (xs .here) trivial).choose_spec
  relation_mem r := nomatch r
  partial_mem p := nomatch p
  partial_comm p := nomatch p
  quantity_comm q xs := by
    cases q
    rw [pullback_read_value R]
    rfl

/-- The native state arrow connects the source model to the actual interpretation pullback. -/
noncomputable def nativeModelHom (lam μ : R) :
    nativeSplitModel R lam μ ⟶ (nativeInterpretation R).pullbackModel (nativeAtomicModel R) :=
  ObjectProperty.homMk (nativeStateMap R lam μ)

/-- The native map and the original operation-word map have the same state component. -/
theorem nativeStateMap_state (lam μ : R) (x : R × R) :
    (nativeStateMap R lam μ).onSort .state x = (projection R lam μ).mapState .state x := rfl

/-- External scalar parameters and scalar observations are fixed pointwise. -/
theorem nativeStateMap_scalar (lam μ : R) (x : R) :
    (nativeStateMap R lam μ).onSort .scalar x = x := rfl

/-- The native source generator at fixed input is exactly the operation-word `apply`. -/
theorem nativeSplit_apply (lam μ u : R) (x : R × R) :
    (nativeSplitStructure R lam μ).total .apply
      (Assignment.cons x (Assignment.cons u Assignment.empty)) =
        ((split R lam μ).step (s := .state) (t := .state) (.apply u) x).get trivial := rfl

/-- Native compaction at fixed input is exactly the operation-word compaction generator. -/
theorem nativeSplit_compact (lam μ t : R) (x : R × R) :
    (nativeSplitStructure R lam μ).total .compact
      (Assignment.cons x (Assignment.cons t Assignment.empty)) =
        ((split R lam μ).step (s := .state) (t := .state) (.compact t) x).get trivial := rfl

/-- The native marked observation is the operation-word split observation. -/
theorem nativeSplit_read (lam μ : R) (x : R × R) :
    (nativeSplitStructure R lam μ).quantity .read (Assignment.cons x Assignment.empty) =
      splitRead R x := rfl

/-- The target native update agrees with the original atomic execution. -/
theorem nativeAtomic_apply (u x : R) :
    (nativeAtomicStructure R).total .apply
      (Assignment.cons x (Assignment.cons u Assignment.empty)) =
        ((atomic R).step (s := .state) (t := .state) u x).get trivial := rfl

/-- The target native read agrees with the original atomic observation. -/
theorem nativeAtomic_read (x : R) :
    (nativeAtomicStructure R).quantity .read (Assignment.cons x Assignment.empty) =
      atomicRead R x := rfl

/-- Interpreting the empty-word replacement makes target compaction the identity. -/
theorem nativePullback_compact (t x : R) :
    ((nativeInterpretation R).pullbackModel (nativeAtomicModel R)).obj.total .compact
      (Assignment.cons x (Assignment.cons t Assignment.empty)) = x :=
  pullback_compact_value R _

/-- The scalar-only signature used for the fixed parameter and observation reduct. -/
def nativeScalarSignature : Signature.{u} where
  SortType := NativeScalarSort R
  Total := PEmpty
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity f := nomatch f
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- The literal common scalar reduct is the given ring's underlying set. -/
def nativeScalarData : Structure (nativeScalarSignature R) where
  carrier _ := R
  total f := nomatch f
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity q := nomatch q

/-- The inclusion of the shared scalar sort into the split vocabulary. -/
def nativeScalarInclusion : Subsignature (nativeScalarSignature R) (nativeSplitSignature R) := by
  let names : SignatureNames (nativeScalarSignature R) (nativeSplitSignature R) :=
    { onSort := fun _ => .scalar
      onTotal := fun f => nomatch f
      onRel := fun r => nomatch r
      onPartial := fun p => nomatch p
      onQuantity := fun q => nomatch q
      totalArity := fun f => nomatch f
      relInputs := fun r => nomatch r
      partialArity := fun p => nomatch p
      quantityArity := fun q => nomatch q }
  refine ⟨names, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b _
    cases a
    cases b
    rfl
  · intro a
    exact nomatch a
  · intro a
    exact nomatch a
  · intro a
    exact nomatch a
  · intro a
    exact nomatch a

omit [CommRing R] in
/-- The scalar-only signature has no symbols. Its carrier family determines
the whole reduct, including the empty partial-domain family. -/
private theorem scalar_structure_ext {A B : Structure (nativeScalarSignature R)}
    (h : A.carrier = B.carrier) : A = B := by
  cases A with
  | mk X f r d p q =>
    cases B with
    | mk Y f' r' d' p' q' =>
      change X = Y at h
      subst Y
      have hd : d = d' := funext fun i => nomatch i
      exact Structure.ext rfl (heq_of_eq (funext fun i => nomatch i))
        (heq_of_eq (funext fun i => nomatch i)) (heq_of_eq hd)
        (Structure.partialValue_heq hd p p' (fun i => nomatch i))
        (heq_of_eq (funext fun i => nomatch i))

/-- The split model carries a literal fixed scalar reduct, as in Definition 2.2. -/
def nativeFixedSplit (lam μ : R) :
    FixedModel (nativeSplitTheory R) (nativeScalarInclusion R) (nativeScalarData R) where
  model := nativeSplitModel R lam μ
  fixed := scalar_structure_ext R rfl

/-- The interpreted atomic model has the identical fixed scalar reduct. -/
noncomputable def nativeFixedTarget :
    FixedModel (nativeSplitTheory R) (nativeScalarInclusion R) (nativeScalarData R) where
  model := (nativeInterpretation R).pullbackModel (nativeAtomicModel R)
  fixed := scalar_structure_ext R rfl

/-- The native map satisfies the existing fixed-model identity condition. -/
theorem nativeModelHom_fixes (lam μ : R) :
    FixedModel.FixesCarriers (nativeFixedSplit R lam μ) (nativeFixedTarget R)
      (nativeModelHom R lam μ) := by
  intro s x
  cases s
  rfl

/-- Example 7.3 is an arrow in the actual Part 1 fixed-data semantic category. -/
noncomputable def nativeFixedHom (lam μ : R) :
    nativeFixedSplit R lam μ ⟶ nativeFixedTarget R :=
  FixedModel.Hom.mk (nativeModelHom R lam μ) (nativeModelHom_fixes R lam μ)

/-- The actual theory-changing semantic arrow of Example 7.3. -/
noncomputable def nativeTotalHom (lam μ : R) :
    TotalModel.ofModel (nativeSplitTheory R) (nativeSplitModel R lam μ) ⟶
      TotalModel.ofModel (nativeAtomicTheory R) (nativeAtomicModel R) :=
  TotalModel.homMk (Theory.ofInterpretation (nativeInterpretation R))
    (FixedModel.Hom.modelHom (nativeFixedHom R lam μ))

/-- Its state component is the original sum projection on every actual ledger state. -/
theorem nativeTotalHom_state (lam μ : R) (x : R × R) :
    (TotalModel.state (nativeTotalHom R lam μ)).hom.onSort .state x = x.1 + x.2 := rfl

/-- Example 7.3's kernel element is sent to zero by the actual native map. -/
theorem nativeStateMap_kernel (lam μ : R) :
    (nativeStateMap R lam μ).onSort .state (1, -1) = (0 : R) := by
  exact projection_kernel R

/-- Over every nonzero commutative ring the actual native state component is noninjective. -/
theorem nativeStateMap_not_injective [Nontrivial R] (lam μ : R) :
    ¬ Function.Injective ((nativeStateMap R lam μ).onSort .state) :=
  projection_not_injective R

/-- An invertible model map is injective at each sort by evaluation of
its inverse on the same carrier. -/
private theorem model_iso_injective {T : Theory.{u}} {A B : Model T}
    (f : A ⟶ B) [IsIso f] (s : T.signature.SortType) : Function.Injective (f.hom.onSort s) := by
  have left (x : A.obj.carrier s) : (inv f).hom.onSort s (f.hom.onSort s x) = x := by
    rw [← Model.comp_apply, IsIso.hom_inv_id, Model.id_apply]
  exact Function.LeftInverse.injective left

/-- A collision persists under total-category composition, since both
the pulled-back second map and the coherence transport act after the first state map. -/
private theorem total_comp_preserves_collision {A B C : TotalModel.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (s : A.base.signature.SortType)
    {x y : A.fiber.obj.carrier s}
    (h : (TotalModel.state f).hom.onSort s x = (TotalModel.state f).hom.onSort s y) :
    (TotalModel.state (f ≫ g)).hom.onSort s x = (TotalModel.state (f ≫ g)).hom.onSort s y := by
  rw [TotalModel.state_comp]
  rw [Model.comp_apply (TotalModel.state f) _ s x, Model.comp_apply (TotalModel.state f) _ s y, h]

/-- The state component of a total isomorphism is injective at every source
sort. The state component of its composite with the inverse is an equality transport. -/
private theorem total_iso_injective {A B : TotalModel.{u}} (f : A ⟶ B) [IsIso f]
    (s : A.base.signature.SortType) : Function.Injective ((TotalModel.state f).hom.onSort s) := by
  intro x y h
  have e := total_comp_preserves_collision f (inv f) s h
  rw [IsIso.hom_inv_id, TotalModel.state_id, Model.eqToHom_apply, Model.eqToHom_apply] at e
  exact (cast_inj _).mp e

/-- Noninjectivity prevents the fixed-model semantic map from being an isomorphism. -/
theorem nativeFixedHom_not_isIso [Nontrivial R] (lam μ : R) :
    ¬ IsIso (nativeFixedHom R lam μ) := by
  intro h
  let f := nativeFixedHom R lam μ
  let F := FixedModel.forget (T := nativeSplitTheory R)
    (names := nativeScalarInclusion R) (data := nativeScalarData R)
  exact nativeStateMap_not_injective R lam μ (model_iso_injective (F.map f) .state)

/-- The theory-changing ledger map is noninvertible for every nonzero commutative ring. -/
theorem nativeTotalHom_not_isIso [Nontrivial R] (lam μ : R) :
    ¬ IsIso (nativeTotalHom R lam μ) := by
  intro h
  exact nativeStateMap_not_injective R lam μ (total_iso_injective (nativeTotalHom R lam μ) .state)

/-- Construction 7.4 retains the noninvertible ledger map as a change object. -/
noncomputable def nativeChange (lam μ : R) : ChangeGroupoid TotalModel.{u} :=
  change TotalModel (nativeTotalHom R lam μ)

/-- Theorem 7.7 retains the same ledger map as an actual degree-one nerve object. -/
noncomputable def nativeNerveEdge (lam μ : R) : ChangeNerveLevel TotalModel.{u} 1 :=
  arbitraryEdge (nativeTotalHom R lam μ)

/-- The change object records the actual noninvertible semantic map. -/
theorem nativeChange_hom_not_isIso [Nontrivial R] (lam μ : R) :
    ¬ IsIso (nativeChange R lam μ).of.hom :=
  nativeTotalHom_not_isIso R lam μ

/-- The actual edge retained by the degree-one nerve is noninvertible. -/
theorem nativeNerveEdge_hom_not_isIso [Nontrivial R] (lam μ : R) :
    ¬ IsIso (nativeNerveEdge R lam μ).of.hom :=
  nativeTotalHom_not_isIso R lam μ

end SHIGURE.SemanticChanges.Ledger
