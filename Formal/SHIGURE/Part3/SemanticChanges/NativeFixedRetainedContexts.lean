import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTransport
import Formal.SHIGURE.Part3.SemanticChanges.TensorSharedVocabulary
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedChosenContextAdapter
import Formal.SHIGURE.Part1.SignatureNameComposition

/-! # Pointwise restriction of the original whole fixed native data

The preimage of each retained declaration context selects the original shared
primitive names and their data. The native reduct square is derived from name
composition and the existing model-pullback laws.
The original D is never assumed to satisfy presentation Laws. These consumers
act on every original fixed model and every original fixed native map.
-/

universe u
noncomputable section
open CategoryTheory
namespace SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise

variable {k : Type u} [CommRing k]

/-- An equality of the original maps reflects an equality in the fixed fiber. -/
private theorem fiber_hom_heq {A B : Type*} [Category* A] [Category* B]
    {p : A ⥤ B} {b : B} {X Y X' Y' : Functor.Fiber p b} (source : X = X') (target : Y = Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (same : HEq f.val g.val) : HEq f g := by
  subst X'
  subst Y'
  exact heq_of_eq (Subtype.ext (eq_of_heq same))

/-- The actual inclusion of a fixed fiber reflects equality of functors. -/
theorem fiberInclusion_reflects_functor_eq {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {p : A ⥤ B} {b : B} {F G : C ⥤ Functor.Fiber p b}
    (same : F ⋙ Functor.Fiber.fiberInclusion = G ⋙ Functor.Fiber.fiberInclusion) : F = G := by
  have objects (X : C) : F.obj X = G.obj X :=
    Functor.Fiber.fiberInclusion_obj_inj (Functor.congr_obj same X)
  exact Functor.hext objects (fun X Y f =>
    fiber_hom_heq (objects X) (objects Y) (Functor.hcongr_hom same f))

/-- A composite signature inclusion keeps the injectivity of each name family. -/
private def compNames {A B C : Signature.{u}}
    (g : Subsignature B C) (f : Subsignature A B) : Subsignature A C :=
  ⟨g.val.comp f.val, g.property.1.comp f.property.1,
    g.property.2.1.comp f.property.2.1,
    g.property.2.2.1.comp f.property.2.2.1,
    g.property.2.2.2.1.comp f.property.2.2.2.1,
    g.property.2.2.2.2.comp f.property.2.2.2.2⟩

/-- Equality of the input list and output sort determines the original arity. -/
theorem retained_arity_ext {S : Type u} {a b : Arity S}
    (hi : a.inputs = b.inputs) (ho : a.output = b.output) : a = b := by
  cases a
  cases b
  cases hi
  cases ho
  rfl

omit [CommRing k] in
/-- Name-only total programs retain their primitive, with only arity casts. -/
theorem namedTotal {A B : Signature.{u}} (n : SignatureNames A B) (f) :
    HEq ((Substitution.ofNames (k := k) n).total f)
      (TensorExpression.total (R := k) (n.onTotal f)) := by
  simp only [Substitution.ofNames, TensorExpression.rename, cast_heq_iff_heq]
  rfl

omit [CommRing k] in
/-- Name-only quantity programs retain their primitive, with only arity casts. -/
theorem namedQuantity {A B : Signature.{u}} (n : SignatureNames A B) (q) :
    HEq ((Substitution.ofNames (k := k) n).quantity q)
      (TensorExpression.quantity (R := k) (n.onQuantity q)) := by
  simp only [Substitution.ofNames, TensorExpression.rename, cast_heq_iff_heq]
  rfl

omit [CommRing k] in
/-- Composition of named programs is the existing composition of typed names. -/
private theorem namedComp {A B C : Signature.{u}}
    (g : SignatureNames B C) (f : SignatureNames A B) :
    (Substitution.ofNames (k := k) g).comp (.ofNames f) = .ofNames (g.comp f) := by
  apply subst_ext_pointwise
    (i := (Substitution.ofNames (k := k) g).comp (.ofNames f))
    (j := Substitution.ofNames (k := k) (g.comp f)) rfl
  · intro op
    exact (comp_names_inner_total (.ofNames g) f op).trans
      ((namedTotal g (f.onTotal op)).trans (namedTotal (g.comp f) op).symm)
  · intro q
    exact (comp_names_inner_quantity (.ofNames g) f q).trans
      ((namedQuantity g (f.onQuantity q)).trans (namedQuantity (g.comp f) q).symm)

omit [CommRing k] in
/-- The substitution of a composite name assignment can be factored through the two named programs. -/
theorem named_comp {A B C : Signature.{u}} (g : SignatureNames B C) (f : SignatureNames A B) :
    (Substitution.ofNames (k := k) g).comp (.ofNames f) = .ofNames (g.comp f) :=
  namedComp g f

/-- Equal written substitutions give the existing primitive comparison witness. -/
theorem equivalent_of_programs {A B : TensorTheory.Presentation k}
    (i j : TensorTheory.Interpretation A B) (same : i.toSubstitution = j.toSubstitution) :
    i.Equivalent j := by
  rcases i with ⟨si, li⟩
  rcases j with ⟨sj, lj⟩
  dsimp only at same
  cases same
  exact ⟨⟨rfl,
    fun _ => ⟨.leaf .refl (equation _ _), .refl _⟩,
    fun _ => ⟨.leaf .refl (equation _ _), .refl _⟩⟩⟩

/-- The original shared signature with no extra equations on its fixed data. -/
private def emptyLaws (K : TensorTheory.Presentation k) : TensorTheory.Presentation k :=
  ⟨K.signature, K.fullDomain, PEmpty, PEmpty.elim⟩

variable {K P : TensorTheory.Presentation k}

/-- The original shared preimage, carrying exactly the retained primitive names. -/
def retainedContext (n : Subsignature K.signature P.signature) (U : Context P) :
    Context (emptyLaws K) := TensorTheory.sharedContext (K := emptyLaws K) n U

/-- Embed the retained shared signature in its original ambient presentation. -/
private def ambientContext (n : Subsignature K.signature P.signature) (U : Context P) :
    Context P where
  selected := (retainedContext n U).selected
  names := compNames n (TensorTheory.sharedNames (K := emptyLaws K) n U)
  lawName := PEmpty.elim
  injectiveLaw := fun {l _} _ => nomatch l
  law_eq := fun l => nomatch l

omit [CommRing k] in
/-- Every retained shared declaration is already present in the ambient context. -/
private theorem ambientInside (n : Subsignature K.signature P.signature) (U : Context P) :
    ambientContext n U ≤ U := by
  intro d hd
  cases d with
  | sort s =>
    obtain ⟨t, rfl⟩ := hd
    exact t.property
  | total f =>
    obtain ⟨t, rfl⟩ := hd
    exact t.property
  | quantity q =>
    obtain ⟨t, rfl⟩ := hd
    exact t.property
  | law l =>
    obtain ⟨t, _⟩ := hd
    exact nomatch t

/-- The actual shared-name inclusion into the endpoint's selected signature. -/
def retainedNames (n : Subsignature K.signature P.signature) (U : Context P) :
    Subsignature (retainedContext n U).selected.signature U.selected.signature :=
  Context.namesOfLE (ambientInside n U)

omit [CommRing k] in
/-- Both paths from retained shared names to the original ambient names agree. -/
private theorem retainedPrograms (n : Subsignature K.signature P.signature) (U : Context P) :
    (Substitution.ofNames (k := k) U.names.val).comp (.ofNames (retainedNames n U).val) =
      (Substitution.ofNames n.val).comp (.ofNames (TensorTheory.sharedNames (K := emptyLaws K) n U).val) := by
  rw [namedComp n.val (TensorTheory.sharedNames (K := emptyLaws K) n U).val]
  exact Context.namesOfLE_square (ambientInside n U)

omit [CommRing k] in
/-- The retained name inclusion gives the same programs through the selected endpoint and
through the shared vocabulary. -/
theorem retained_names_square (n : Subsignature K.signature P.signature) (U : Context P) :
    (Substitution.ofNames (k := k) U.names.val).comp (.ofNames (retainedNames n U).val) =
      (Substitution.ofNames n.val).comp (.ofNames (retainedContext n U).names.val) :=
  retainedPrograms n U

/-- The original whole fixed tensor data restricted to its actual shared preimage. -/
def retainedData (n : Subsignature K.signature P.signature) (U : Context P)
    (R : CommAlgCat.{u} k) (D : TensorStructure R K.signature) :
    TensorStructure R (retainedContext n U).selected.signature :=
  (TensorTheory.pullback (Substitution.ofNames (k := R) (TensorTheory.sharedNames (K := emptyLaws K) n U).val)).obj D

/-- The original model restriction commutes with the actual whole shared-data reduct. -/
theorem retainedSquare (n : Subsignature K.signature P.signature) (U : Context P)
    (R : CommAlgCat.{u} k) :
    fixedReduct n R ⋙ TensorTheory.pullback (.ofNames (k := R) (TensorTheory.sharedNames (K := emptyLaws K) n U).val) =
      modelPullback U.inclusion R ⋙ fixedReduct (retainedNames n U) R := by
  have scalarSquare :
      ((Substitution.ofNames (k := k) U.names.val).comp
        (.ofNames (retainedNames n U).val)).mapScalars (algebraMap k R) =
      ((Substitution.ofNames (k := k) n.val).comp
        (.ofNames (TensorTheory.sharedNames (K := emptyLaws K) n U).val)).mapScalars
          (algebraMap k R) :=
    congrArg (fun s => s.mapScalars (algebraMap k R)) (retainedPrograms n U)
  rw [mapScalars_comp_subst, mapScalars_comp_subst,
    mapScalars_names, mapScalars_names, mapScalars_names, mapScalars_names] at scalarSquare
  change (modelsProperty P R).ι ⋙
      (TensorTheory.pullback (.ofNames (k := R) n.val) ⋙
        TensorTheory.pullback (.ofNames (k := R) (TensorTheory.sharedNames (K := emptyLaws K) n U).val)) =
    (modelsProperty P R).ι ⋙
      (TensorTheory.pullback ((Substitution.ofNames (k := k) U.names.val).mapScalars (algebraMap k R)) ⋙
        TensorTheory.pullback (.ofNames (k := R) (retainedNames n U).val))
  rw [mapScalars_names, TensorTheory.pullback_comp, TensorTheory.pullback_comp, scalarSquare]

/-- Restrict every original fixed model and every original fixed native H. -/
def retainedFixedModels (n : Subsignature K.signature P.signature) (U : Context P)
    (R : CommAlgCat.{u} k) (D : TensorStructure R K.signature) :
    FixedModels n R D ⥤ FixedModels (retainedNames n U) R (retainedData n U R D) :=
  NativeFixedReduct.transport (fixedReduct n R) (fixedReduct (retainedNames n U) R)
    (modelPullback U.inclusion R)
    (TensorTheory.pullback (.ofNames (k := R) (TensorTheory.sharedNames (K := emptyLaws K) n U).val)) (retainedSquare n U R) D

/-- Restriction keeps exactly the native image of each independent original model. -/
theorem retainedFixedModels_obj (n : Subsignature K.signature P.signature) (U : Context P)
    (R : CommAlgCat.{u} k) (D : TensorStructure R K.signature) (A : FixedModels n R D) :
    ((retainedFixedModels n U R D).obj A).val = (modelPullback U.inclusion R).obj A.val := rfl

/-- Restriction keeps exactly the native image of every original fixed H. -/
theorem retainedFixedModels_map (n : Subsignature K.signature P.signature) (U : Context P)
    (R : CommAlgCat.{u} k) (D : TensorStructure R K.signature)
    {A B : FixedModels n R D} (H : A ⟶ B) :
    ((retainedFixedModels n U R D).map H).val = (modelPullback U.inclusion R).map H.val := rfl

namespace Specified
open TensorTheory.Specified

variable {K P : TensorTheory.Specified.Presentation k}

/-- Empty written Laws on the original specified primitive vocabulary. -/
private def emptySpecified (K : TensorTheory.Specified.Presentation k) :
    TensorTheory.Specified.Presentation k where
  totalTheory := emptyLaws K.totalTheory
  Rel := K.Rel
  Partial := K.Partial
  relInputs := K.relInputs
  partialArity := K.partialArity

/-- The retained preimage of every original total, relation and partial name. -/
def retainedContext (n : Subsignature K.signature P.signature) (U : TensorTheory.Specified.Context P) :
    TensorTheory.Specified.Context (emptySpecified K) :=
  TensorTheory.Specified.sharedContext (K := emptySpecified K) n U

/-- The full specified shared inclusion, including ordered relation and domain slots. -/
def sharedNames (n : Subsignature K.signature P.signature) (U : TensorTheory.Specified.Context P) :
    Subsignature (retainedContext n U).selected.signature K.signature := by
  let C := retainedContext n U
  let t := C.total.names
  exact ⟨{
    onSort := t.val.onSort, onTotal := t.val.onTotal, onQuantity := t.val.onQuantity
    onRel := Subtype.val, onPartial := Subtype.val
    totalArity := t.val.totalArity, quantityArity := t.val.quantityArity
    relInputs := (TensorTheory.Specified.Context.inclusion C).relationInputs
    partialArity p := by
      apply retained_arity_ext
      · exact (TensorTheory.Specified.Context.inclusion C).partialInputs p
      · exact (TensorTheory.Specified.Context.inclusion C).partialOutput p },
    t.property.1, t.property.2.1, Subtype.val_injective,
    Subtype.val_injective, t.property.2.2.2.2⟩

/-- The total portion uses the existing context inclusion instead of new arity proofs. -/
private def totalTarget (n : Subsignature K.signature P.signature) (U : TensorTheory.Specified.Context P) :=
  RetainedPointwise.retainedNames (TensorTheory.Specified.totalNames n) U.total

/-- The original ambient sort embedding reads the same retained shared sort. -/
private theorem targetSort (n : Subsignature K.signature P.signature) (U : TensorTheory.Specified.Context P)
    (s : (retainedContext n U).selected.signature.SortType) :
    U.total.names.val.onSort ((totalTarget n U).val.onSort s) =
      n.val.onSort ((sharedNames n U).val.onSort s) :=
  TensorTheory.Context.namesOfLE_sort
    (ambientInside (TensorTheory.Specified.totalNames n) U.total) s

/-- Actual retained specified names into the selected endpoint signature. -/
def retainedNames (n : Subsignature K.signature P.signature) (U : TensorTheory.Specified.Context P) :
    Subsignature (retainedContext n U).selected.signature U.selected.signature := by
  let C := retainedContext n U
  let m := sharedNames n U
  let t := totalTarget n U
  let relation (r : C.selected.Rel) : U.selected.Rel := ⟨n.val.onRel r.val, r.property⟩
  let partialOp (p : C.selected.Partial) : U.selected.Partial := ⟨n.val.onPartial p.val, p.property⟩
  have inputs (xs : List C.selected.signature.SortType) (ys : List U.selected.signature.SortType)
      (zs : List K.signature.SortType) (ws : List P.signature.SortType)
      (hm : xs.map m.val.onSort = zs) (hn : zs.map n.val.onSort = ws)
      (hu : ys.map U.total.names.val.onSort = ws) : xs.map t.val.onSort = ys := by
    apply List.map_injective_iff.mpr U.total.names.property.1
    calc
      (xs.map t.val.onSort).map U.total.names.val.onSort =
          (xs.map m.val.onSort).map n.val.onSort := by
        simp only [List.map_map]
        exact congrArg (fun f => xs.map f) (funext (targetSort n U))
      _ = ws := by rw [hm, hn]
      _ = ys.map U.total.names.val.onSort := hu.symm
  exact ⟨{
    onSort := t.val.onSort, onTotal := t.val.onTotal, onQuantity := t.val.onQuantity
    onRel := relation, onPartial := partialOp
    totalArity := t.val.totalArity, quantityArity := t.val.quantityArity
    relInputs r := inputs _ _ _ _ (m.val.relInputs r) (n.val.relInputs r.val)
      ((TensorTheory.Specified.Context.inclusion U).relationInputs (relation r))
    partialArity p := by
      apply retained_arity_ext
      · exact inputs _ _ _ _ (congrArg Arity.inputs (m.val.partialArity p))
          (congrArg Arity.inputs (n.val.partialArity p.val))
          ((TensorTheory.Specified.Context.inclusion U).partialInputs (partialOp p))
      · apply U.total.names.property.1
        exact (targetSort n U _).trans
          ((congrArg n.val.onSort (congrArg Arity.output (m.val.partialArity p))).trans
            ((congrArg Arity.output (n.val.partialArity p.val)).trans
              ((TensorTheory.Specified.Context.inclusion U).partialOutput (partialOp p)).symm)) },
    t.property.1, t.property.2.1,
    (by intro a b h; exact Subtype.ext (n.property.2.2.1 (congrArg Subtype.val h))),
    (by intro a b h; exact Subtype.ext (n.property.2.2.2.1 (congrArg Subtype.val h))),
    t.property.2.2.2.2⟩

/-- Named full-vocabulary inclusion from the empty-Law original shared theory. -/
private def originalInclusion (n : Subsignature K.signature P.signature) :
    TensorTheory.Specified.Interpretation (emptySpecified K) P where
  program := {
    toSubstitution := .ofNames (TensorTheory.Specified.totalNames n).val
    lawProof := fun l => nomatch l }
  relation := n.val.onRel
  partialOp := n.val.onPartial
  relationInputs := n.val.relInputs
  partialInputs p := congrArg Arity.inputs (n.val.partialArity p)
  partialOutput p := congrArg Arity.output (n.val.partialArity p)

/-- Named inclusion of the retained shared theory in the selected endpoint. -/
private def retainedInclusion (n : Subsignature K.signature P.signature) (U : TensorTheory.Specified.Context P) :
    TensorTheory.Specified.Interpretation (retainedContext n U).selected U.selected where
  program := {
    toSubstitution := .ofNames (totalTarget n U).val
    lawProof := fun l => nomatch l }
  relation := (retainedNames n U).val.onRel
  partialOp := (retainedNames n U).val.onPartial
  relationInputs := (retainedNames n U).val.relInputs
  partialInputs p := congrArg Arity.inputs ((retainedNames n U).val.partialArity p)
  partialOutput p := congrArg Arity.output ((retainedNames n U).val.partialArity p)

omit [CommRing k] in
/-- Structure equality is determined by the programs and the two native name maps. -/
private theorem domainSubstExt {A B : Signature.{u}}
    {i j : SpecifiedDomainSubstitution k A B}
    (h : i.toSubstitution = j.toSubstitution)
    (hr : i.relation = j.relation) (hp : i.partialOp = j.partialOp) : i = j := by
  cases i
  cases j
  cases h
  cases hr
  cases hp
  rfl

/-- A named total program and native relation/partial names give the original whole reduct. -/
private theorem namedSubstitution {A B : TensorTheory.Specified.Presentation k}
    (i : TensorTheory.Specified.Interpretation A B) (n : Subsignature A.signature B.signature)
    (ht : i.program.toSubstitution = .ofNames (TensorTheory.Specified.totalNames n).val)
    (hr : i.relation = n.val.onRel) (hp : i.partialOp = n.val.onPartial) :
    i.substitution = TensorTheory.Specified.fixedNamesSubstitution n (CommAlgCat.of k k) := by
  have sorts : i.substitution.toSubstitution.onSort =
      (Substitution.ofNames (k := k) n.val).onSort := by
    change i.program.toSubstitution.onSort = n.val.onSort
    exact congrArg
      (fun t : Substitution k A.totalTheory.signature B.totalTheory.signature => t.onSort) ht
  apply domainSubstExt
  · apply subst_ext_pointwise (i := i.substitution.toSubstitution)
      (j := Substitution.ofNames (k := k) n.val) sorts
    · intro f
      have translated : HEq (i.substitution.total f) ((i.program.total f).rename B.names) := by
        simp only [TensorTheory.Specified.Interpretation.substitution, eq_mp_eq_cast, cast_heq_iff_heq]
        rfl
      have renameTotal {a b : Substitution k A.totalTheory.signature B.totalTheory.signature}
          (h : a = b) : HEq ((a.total f).rename B.names) ((b.total f).rename B.names) := by
        cases h
        rfl
      have composition := substitution_comp_total_heq
        (Substitution.ofNames (k := k) (TensorTheory.Specified.totalNames n).val)
        (Substitution.ofNames B.names) f
      rw [Substitution.ofNames_expression] at composition
      refine translated.trans ((renameTotal ht).trans (composition.symm.trans
        ((comp_names_inner_total (Substitution.ofNames (k := k) B.names)
          (TensorTheory.Specified.totalNames n).val f).trans ?_)))
      exact (namedTotal B.names ((TensorTheory.Specified.totalNames n).val.onTotal f)).trans
        (namedTotal n.val f).symm
    · intro q
      have translated : HEq (i.substitution.quantity q) ((i.program.quantity q).rename B.names) := by
        simp only [TensorTheory.Specified.Interpretation.substitution, eq_mp_eq_cast, cast_heq_iff_heq]
        rfl
      have renameQuantity {a b : Substitution k A.totalTheory.signature B.totalTheory.signature}
          (h : a = b) : HEq ((a.quantity q).rename B.names) ((b.quantity q).rename B.names) := by
        cases h
        rfl
      have composition := substitution_comp_quantity_heq
        (Substitution.ofNames (k := k) (TensorTheory.Specified.totalNames n).val)
        (Substitution.ofNames B.names) q
      rw [Substitution.ofNames_expression] at composition
      refine translated.trans ((renameQuantity ht).trans (composition.symm.trans
        ((comp_names_inner_quantity (Substitution.ofNames (k := k) B.names)
          (TensorTheory.Specified.totalNames n).val q).trans ?_)))
      exact (namedQuantity B.names ((TensorTheory.Specified.totalNames n).val.onQuantity q)).trans
        (namedQuantity n.val q).symm
  · exact hr
  · exact hp

/-- Forgetting an existing named model pullback is exactly its native whole reduct. -/
theorem forgetNamed {A B : TensorTheory.Specified.Presentation k}
    (i : TensorTheory.Specified.Interpretation A B) (n : Subsignature A.signature B.signature)
    (ht : i.program.toSubstitution = .ofNames (TensorTheory.Specified.totalNames n).val)
    (hr : i.relation = n.val.onRel) (hp : i.partialOp = n.val.onPartial)
    (R : CommAlgCat.{u} k) :
    TensorTheory.Specified.pullback i R ⋙ (TensorTheory.Specified.modelProperty A R).ι =
      TensorTheory.Specified.fixedReduct n R := by
  have scalar : i.substitution.mapScalars (algebraMap k R) =
      TensorTheory.Specified.fixedNamesSubstitution n R := by
    rw [namedSubstitution i n ht hr hp]
    apply domainSubstExt
    · exact mapScalars_names n.val (algebraMap k R)
    · rfl
    · rfl
  change (TensorTheory.Specified.modelProperty B R).ι ⋙ domainPullback
      (i.substitution.mapScalars (algebraMap k R)) = _
  rw [scalar]
  rfl

/-- Both existing interpretation paths have the same original named programs and diagram names. -/
private theorem retainedArrowSquare (n : Subsignature K.signature P.signature)
    (U : TensorTheory.Specified.Context P) :
    ((originalInclusion n).comp (TensorTheory.Specified.Context.inclusion (retainedContext n U))).arrow =
      ((TensorTheory.Specified.Context.inclusion U).comp (retainedInclusion n U)).arrow := by
  apply Quotient.sound
  refine ⟨?_, rfl, rfl⟩
  apply equivalent_of_programs
  change (Substitution.ofNames (k := k) (TensorTheory.Specified.totalNames n).val).comp
      (.ofNames (TensorTheory.sharedNames (TensorTheory.Specified.totalNames n) U.total).val) =
    (Substitution.ofNames U.total.names.val).comp (.ofNames (totalTarget n U).val)
  exact (RetainedPointwise.retainedPrograms (TensorTheory.Specified.totalNames n) U.total).symm

/-- The original whole specified data restricted on all relation submodules, domains and values. -/
def retainedData (n : Subsignature K.signature P.signature) (U : TensorTheory.Specified.Context P)
    (R : CommAlgCat.{u} k) (D : TensorDomainStructure.Diagrams R K.signature) :
    TensorDomainStructure.Diagrams R (retainedContext n U).selected.signature :=
  (domainPullback (TensorTheory.Specified.fixedNamesSubstitution (sharedNames n U) R)).obj D

/-- The original fixed native reduct square follows from existing model composition. -/
theorem retainedSquare (n : Subsignature K.signature P.signature) (U : TensorTheory.Specified.Context P)
    (R : CommAlgCat.{u} k) :
    TensorTheory.Specified.fixedReduct n R ⋙
        domainPullback (TensorTheory.Specified.fixedNamesSubstitution (sharedNames n U) R) =
      TensorTheory.Specified.pullback U.inclusion R ⋙
        TensorTheory.Specified.fixedReduct (retainedNames n U) R := by
  let C := retainedContext n U
  let inclC := TensorTheory.Specified.Context.inclusion C
  have forgetOriginal := forgetNamed (originalInclusion n) n rfl rfl rfl R
  have forgetC := forgetNamed inclC (sharedNames n U) rfl rfl rfl R
  have forgetRetained := forgetNamed (retainedInclusion n U) (retainedNames n U) rfl rfl rfl R
  change TensorTheory.Specified.fixedReduct n R ⋙
      domainPullback (TensorTheory.Specified.fixedNamesSubstitution (sharedNames n U) R) = _
  rw [← forgetOriginal]
  change TensorTheory.Specified.pullback (originalInclusion n) R ⋙
      TensorTheory.Specified.fixedReduct (P := emptySpecified K) (sharedNames n U) R = _
  rw [← forgetC, ← forgetRetained]
  change (TensorTheory.Specified.pullback (originalInclusion n) R ⋙
      TensorTheory.Specified.pullback inclC R) ⋙ (TensorTheory.Specified.modelProperty C.selected R).ι =
    (TensorTheory.Specified.pullback U.inclusion R ⋙
      TensorTheory.Specified.pullback (retainedInclusion n U) R) ⋙
        (TensorTheory.Specified.modelProperty C.selected R).ι
  rw [TensorTheory.Specified.theory_composition, TensorTheory.Specified.theory_composition,
    TensorTheory.Specified.pullback_of_arrow_eq _ _ (retainedArrowSquare n U) R]

/-- Restrict every original fixed specified model and every whole native fixed H. -/
def retainedFixedModels (n : Subsignature K.signature P.signature) (U : TensorTheory.Specified.Context P)
    (R : CommAlgCat.{u} k) (D : TensorDomainStructure.Diagrams R K.signature) :
    TensorTheory.Specified.FixedModels n R D ⥤
      TensorTheory.Specified.FixedModels (retainedNames n U) R (retainedData n U R D) :=
  NativeFixedReduct.transport
    (TensorTheory.Specified.fixedReduct n R)
    (TensorTheory.Specified.fixedReduct (retainedNames n U) R)
    (TensorTheory.Specified.pullback U.inclusion R)
    (domainPullback (TensorTheory.Specified.fixedNamesSubstitution (sharedNames n U) R))
    (retainedSquare n U R) D

/-- Every independent original model is sent to its actual whole native restriction. -/
theorem retainedFixedModels_obj (n : Subsignature K.signature P.signature) (U : TensorTheory.Specified.Context P)
    (R : CommAlgCat.{u} k) (D : TensorDomainStructure.Diagrams R K.signature)
    (A : TensorTheory.Specified.FixedModels n R D) :
    ((retainedFixedModels n U R D).obj A).val = (TensorTheory.Specified.pullback U.inclusion R).obj A.val := rfl

/-- Every fixed H is sent to the existing map on all submodules and partial values. -/
theorem retainedFixedModels_map (n : Subsignature K.signature P.signature) (U : TensorTheory.Specified.Context P)
    (R : CommAlgCat.{u} k) (D : TensorDomainStructure.Diagrams R K.signature)
    {A B : TensorTheory.Specified.FixedModels n R D} (H : A ⟶ B) :
    ((retainedFixedModels n U R D).map H).val = (TensorTheory.Specified.pullback U.inclusion R).map H.val := rfl

end Specified
end SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise
