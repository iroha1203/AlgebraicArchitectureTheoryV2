import Formal.SHIGURE.Part3.SemanticChanges.TensorDerivationContexts

/-! # Name inclusions on selected tensor theories and all linear model maps -/

open CategoryTheory
universe u j h
open scoped Classical
noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory
variable {k : Type u} [CommRing k] {P Q : Presentation k}

/-- Contexts use inclusion of their actual retained declaration names (Setting 7.1). -/
instance : Preorder (Context P) := Preorder.lift Context.kept

/-- The unique preimage of a retained sort under the selected embedding. -/
def Context.readSort (V : Context P) (s : P.signature.SortType)
    (hs : Declaration.sort s ∈ V.kept) : V.selected.signature.SortType := Classical.choose hs

omit [CommRing k] in
/-- Reading a retained sort is a preimage for the selected embedding. -/
theorem Context.readSort_spec (V : Context P) (s : P.signature.SortType)
    (hs : Declaration.sort s ∈ V.kept) : V.names.val.onSort (V.readSort s hs) = s :=
  Classical.choose_spec hs

omit [CommRing k] in
/-- A named total program differs from its named primitive only by arity transport. -/
private theorem named_total {A B : Signature.{u}} (n : SignatureNames A B) (f) :
    HEq ((Substitution.ofNames (k := k) n).total f) (TensorExpression.total (R := k) (n.onTotal f)) := by
  simp only [Substitution.ofNames, TensorExpression.rename, cast_heq_iff_heq]
  rfl

omit [CommRing k] in
/-- A named quantity program differs from its named primitive only by arity transport. -/
private theorem named_quantity {A B : Signature.{u}} (n : SignatureNames A B) (q) :
    HEq ((Substitution.ofNames (k := k) n).quantity q) (TensorExpression.quantity (R := k) (n.onQuantity q)) := by
  simp only [Substitution.ofNames, TensorExpression.rename, cast_heq_iff_heq]
  rfl

omit [CommRing k] in
/-- Equal total names give heterogeneous equality of their typed primitive expressions. -/
private theorem total_name_heq {A : Signature.{u}} {f g : A.Total} (h : f = g) :
    HEq (TensorExpression.total (R := k) f) (TensorExpression.total (R := k) g) := by
  cases h
  rfl

omit [CommRing k] in
/-- Equal quantity names give heterogeneous equality of their typed primitive expressions. -/
private theorem quantity_name_heq {A : Signature.{u}} {q r : A.Quantity} (h : q = r) :
    HEq (TensorExpression.quantity (R := k) q) (TensorExpression.quantity (R := k) r) := by
  cases h
  rfl

omit [CommRing k] in
/-- Equality of the primitive names determines a name-only substitution. -/
private theorem named_subst_ext {A B : Signature.{u}} (n m : SignatureNames A B)
    (hs : n.onSort = m.onSort) (ht : ∀ f, n.onTotal f = m.onTotal f)
    (hq : ∀ q, n.onQuantity q = m.onQuantity q) :
    Substitution.ofNames (k := k) n = Substitution.ofNames m := by
  apply subst_ext_pointwise hs
  · intro f
    exact (named_total n f).trans ((total_name_heq (ht f)).trans
        (named_total m f).symm)
  · intro q
    exact (named_quantity n q).trans ((quantity_name_heq (hq q)).trans
        (named_quantity m q).symm)

omit [CommRing k] in
/-- Composition of name-only programs is determined by composition of their primitive names. -/
private theorem named_subst_comp {A B C : Signature.{u}}
    (n : SignatureNames A B) (m : SignatureNames B C) (p : SignatureNames A C)
    (hs : m.onSort ∘ n.onSort = p.onSort)
    (ht : ∀ f, m.onTotal (n.onTotal f) = p.onTotal f)
    (hq : ∀ q, m.onQuantity (n.onQuantity q) = p.onQuantity q) :
    (Substitution.ofNames (k := k) m).comp (.ofNames n) = .ofNames p := by
  apply subst_ext_pointwise hs
  · intro f
    exact (comp_names_inner_total (.ofNames m) n f).trans
      ((named_total m (n.onTotal f)).trans ((total_name_heq (ht f)).trans (named_total p f).symm))
  · intro q
    exact (comp_names_inner_quantity (.ofNames m) n q).trans
      ((named_quantity m (n.onQuantity q)).trans ((quantity_name_heq (hq q)).trans (named_quantity p q).symm))

/-- Name-only substitutions with equal programs induce the same presentation arrow.
The Law derivation trees stay in the representatives, and are forgotten only by the existing quotient. -/
private theorem arrow_eq_of_subst {A B : Presentation k} (i j : Interpretation A B)
    (h : i.toSubstitution = j.toSubstitution) : i.arrow = j.arrow := by
  apply Quotient.sound
  cases i with
  | mk si pi =>
    cases j with
    | mk sj pj =>
      dsimp only at h
      cases h
      exact ⟨⟨rfl, fun f => ⟨.leaf .refl (equation _ _), .refl _⟩,
        fun q => ⟨.leaf .refl (equation _ _), .refl _⟩⟩⟩

omit [CommRing k] in
/-- Postcomposition with a selected name embedding reflects equality of written substitutions. -/
private theorem subst_names_cancel {A B C : Signature.{u}} (n : Subsignature B C)
    {i j : Substitution k A B}
    (h : (Substitution.ofNames n.val).comp i = (Substitution.ofNames n.val).comp j) : i = j := by
  have hs : i.onSort = j.onSort := by
    funext s
    exact n.property.1 (congrFun (congrArg Substitution.onSort h) s)
  apply subst_ext_pointwise hs
  · intro f
    have field {a b : Substitution k A C} (e : a = b) (f : A.Total) : HEq (a.total f) (b.total f) := by
      cases e
      rfl
    have hf := field h f
    have hi := (substitution_comp_total_heq i (.ofNames n.val) f).trans
      (heq_of_eq (Substitution.ofNames_expression n.val (i.total f)))
    have hj := (substitution_comp_total_heq j (.ofNames n.val) f).trans
      (heq_of_eq (Substitution.ofNames_expression n.val (j.total f)))
    apply expression_rename_injective n
      (congrArg (fun g => (TensorShape.arguments ((A.totalArity f).inputs.map g)).rename n.val.onSort) hs)
      (congrArg (fun g => (TensorShape.sort (g (A.totalArity f).output)).rename n.val.onSort) hs)
    exact hi.symm.trans (hf.trans hj)
  · intro q
    have field {a b : Substitution k A C} (e : a = b) (q : A.Quantity) : HEq (a.quantity q) (b.quantity q) := by
      cases e
      rfl
    have hq := field h q
    have hi := (substitution_comp_quantity_heq i (.ofNames n.val) q).trans
      (heq_of_eq (Substitution.ofNames_expression n.val (i.quantity q)))
    have hj := (substitution_comp_quantity_heq j (.ofNames n.val) q).trans
      (heq_of_eq (Substitution.ofNames_expression n.val (j.quantity q)))
    apply expression_rename_injective n
      (congrArg (fun g => (TensorShape.arguments ((A.quantityArity q).inputs.map g)).rename n.val.onSort) hs)
      (congrArg (fun g => (TensorShape.sort (g (A.quantityArity q).output)).rename n.val.onSort) hs)
    exact hi.symm.trans (hq.trans hj)

omit [CommRing k] in
/-- An injective name inclusion reflects equality of the programs postcomposed with it. -/
theorem Substitution.ofNames_comp_cancel {A B C : Signature.{u}} (n : Subsignature B C)
    {i j : Substitution k A B}
    (h : (Substitution.ofNames n.val).comp i = (Substitution.ofNames n.val).comp j) : i = j :=
  subst_names_cancel n h

/-- A larger selected presentation contains a unique name for each smaller name. -/
def Context.namesOfLE {U V : Context P} (h : U ≤ V) : Subsignature U.selected.signature V.selected.signature := by
  let sort (s) := V.readSort (U.names.val.onSort s) (h (show Declaration.sort _ ∈ U.kept from ⟨s,rfl⟩))
  let total (f : U.selected.signature.Total) := Classical.choose
    (show ∃ p, V.names.val.onTotal p = U.names.val.onTotal f from
      h (show Declaration.total _ ∈ U.kept from ⟨f,rfl⟩))
  let quant (q : U.selected.signature.Quantity) := Classical.choose
    (show ∃ p, V.names.val.onQuantity p = U.names.val.onQuantity q from
      h (show Declaration.quantity _ ∈ U.kept from ⟨q,rfl⟩))
  have hs (s) : V.names.val.onSort (sort s) = U.names.val.onSort s :=
    V.readSort_spec _ _
  have ht (f) : V.names.val.onTotal (total f) = U.names.val.onTotal f :=
    Classical.choose_spec (show ∃ p, V.names.val.onTotal p = U.names.val.onTotal f from
      h (show Declaration.total _ ∈ U.kept from ⟨f,rfl⟩))
  have hq (q) : V.names.val.onQuantity (quant q) = U.names.val.onQuantity q :=
    Classical.choose_spec (show ∃ p, V.names.val.onQuantity p = U.names.val.onQuantity q from
      h (show Declaration.quantity _ ∈ U.kept from ⟨q,rfl⟩))
  have arity (a : Arity U.selected.signature.SortType) (b : Arity V.selected.signature.SortType)
      (ha : (⟨a.inputs.map U.names.val.onSort, U.names.val.onSort a.output⟩ : Arity P.signature.SortType) =
        ⟨b.inputs.map V.names.val.onSort, V.names.val.onSort b.output⟩) :
      (⟨a.inputs.map sort, sort a.output⟩ : Arity V.selected.signature.SortType) = b := by
    have hi : (a.inputs.map sort).map V.names.val.onSort = b.inputs.map V.names.val.onSort := by
      rw [List.map_map]
      exact (congrArg (fun f => a.inputs.map f) (funext hs)).trans (congrArg Arity.inputs ha)
    have ho : V.names.val.onSort (sort a.output) = V.names.val.onSort b.output :=
      (hs a.output).trans (congrArg Arity.output ha)
    have hi' := List.map_injective_iff.mpr V.names.property.1 hi
    have ho' := V.names.property.1 ho
    cases b
    dsimp only at hi' ho'
    cases hi'
    cases ho'
    rfl
  exact ⟨{ onSort := sort, onTotal := total, onQuantity := quant
           onRel := U.selected.fullDomain.noRelations.elim
           onPartial := U.selected.fullDomain.noPartial.elim
           totalArity f := arity _ _ ((U.names.val.totalArity f).trans
             ((congrArg P.signature.totalArity (ht f)).symm.trans (V.names.val.totalArity (total f)).symm))
           quantityArity q := arity _ _ ((U.names.val.quantityArity q).trans
             ((congrArg P.signature.quantityArity (hq q)).symm.trans (V.names.val.quantityArity (quant q)).symm))
           relInputs := U.selected.fullDomain.noRelations.elim
           partialArity := U.selected.fullDomain.noPartial.elim }, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact U.names.property.1 ((hs a).symm.trans ((congrArg V.names.val.onSort hab).trans (hs b)))
    · intro a b hab
      exact U.names.property.2.1 ((ht a).symm.trans ((congrArg V.names.val.onTotal hab).trans (ht b)))
    · intro r
      exact U.selected.fullDomain.noRelations.elim r
    · intro p
      exact U.selected.fullDomain.noPartial.elim p
    · intro a b hab
      exact U.names.property.2.2.2.2 ((hq a).symm.trans ((congrArg V.names.val.onQuantity hab).trans (hq b)))⟩

omit [CommRing k] in
/-- Inclusion of contexts composes with the ambient sort embedding. -/
theorem Context.namesOfLE_sort {U V : Context P} (h : U ≤ V) (s) :
    V.names.val.onSort ((Context.namesOfLE h).val.onSort s) = U.names.val.onSort s :=
  V.readSort_spec (U.names.val.onSort s) (h (show Declaration.sort _ ∈ U.kept from ⟨s,rfl⟩))

omit [CommRing k] in
/-- Inclusion of contexts composes with the ambient total-operation embedding. -/
theorem Context.namesOfLE_total {U V : Context P} (h : U ≤ V) (f) :
    V.names.val.onTotal ((Context.namesOfLE h).val.onTotal f) = U.names.val.onTotal f :=
  Classical.choose_spec (show ∃ p, V.names.val.onTotal p = U.names.val.onTotal f from
    h (show Declaration.total _ ∈ U.kept from ⟨f,rfl⟩))

omit [CommRing k] in
/-- Inclusion of contexts composes with the ambient quantity embedding. -/
theorem Context.namesOfLE_quantity {U V : Context P} (h : U ≤ V) (q) :
    V.names.val.onQuantity ((Context.namesOfLE h).val.onQuantity q) = U.names.val.onQuantity q :=
  Classical.choose_spec (show ∃ p, V.names.val.onQuantity p = U.names.val.onQuantity q from
    h (show Declaration.quantity _ ∈ U.kept from ⟨q,rfl⟩))

omit [CommRing k] in
/-- The inclusion programs commute with the fixed ambient embedding. -/
theorem Context.namesOfLE_square {U V : Context P} (h : U ≤ V) :
    (Substitution.ofNames (k := k) V.names.val).comp (.ofNames (Context.namesOfLE h).val) =
      .ofNames U.names.val :=
  named_subst_comp _ _ _ (funext (Context.namesOfLE_sort h))
    (Context.namesOfLE_total h) (Context.namesOfLE_quantity h)

/-- The name-only interpretation carries each retained Law to its named original leaf. -/
def Context.inclusion (U : Context P) : Interpretation U.selected P where
  toSubstitution := .ofNames U.names.val
  lawProof l := ⟨.required (U.lawName l), by
    change Valid P (.required (U.lawName l)) ((Substitution.ofNames U.names.val).equation (U.selected.law l))
    rw [Substitution.ofNames_equation, U.law_eq]
    exact .required _⟩

/-- Retained Laws keep their original Law names under a context inclusion. -/
def Context.between {U V : Context P} (h : U ≤ V) : Interpretation U.selected V.selected where
  toSubstitution := .ofNames (Context.namesOfLE h).val
  lawProof l := ⟨.required (Classical.choose
    (show ∃ p, V.lawName p = U.lawName l from h (show Declaration.law _ ∈ U.kept from ⟨l,rfl⟩))), by
    let n := Classical.choose
      (show ∃ p, V.lawName p = U.lawName l from h (show Declaration.law _ ∈ U.kept from ⟨l,rfl⟩))
    have hn : V.lawName n = U.lawName l := Classical.choose_spec
      (show ∃ p, V.lawName p = U.lawName l from h (show Declaration.law _ ∈ U.kept from ⟨l,rfl⟩))
    have he : (Substitution.ofNames (Context.namesOfLE h).val).equation (U.selected.law l) =
        V.selected.law n := by
      apply law_rename_injective V.names
      rw [← Substitution.ofNames_equation, substitution_equation_comp, Context.namesOfLE_square,
        Substitution.ofNames_equation, U.law_eq, V.law_eq, hn]
    change Valid V.selected (.required n)
      ((Substitution.ofNames (Context.namesOfLE h).val).equation (U.selected.law l))
    rw [he]
    exact .required n⟩

/-- Restrict actual models and every structure-preserving linear family. -/
def Context.models {U V : Context P} (h : U ≤ V) (R : CommAlgCat.{u} k) :=
  modelPullback (Context.between h) R

/-- Restriction acts on every linear family by the retained sort map. -/
theorem Context.models_onSort {U V : Context P} (h : U ≤ V) (R : CommAlgCat.{u} k)
    {A B : Models V.selected R} (f : A ⟶ B) (s) :
    ((Context.models h R).map f).hom.onSort s = f.hom.onSort ((Context.namesOfLE h).val.onSort s) := rfl

/-- The context functor commutes with coefficient extension on all models and arrows. -/
theorem Context.coefficientSquare {U V : Context P} (h : U ≤ V) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    Context.models h R ⋙ coefficientChange U.selected f =
      coefficientChange V.selected f ⋙ Context.models h S := model_coefficient_square _ _

/-- Context restriction has the identity presentation arrow at a repeated context. -/
theorem Context.between_id (U : Context P) : (Context.between (le_refl U)).arrow = 𝟙 U.selected := by
  apply arrow_eq_of_subst _ (Interpretation.identity U.selected)
  apply named_subst_ext
  · funext s
    exact U.names.property.1 (Context.namesOfLE_sort (le_refl U) s)
  · intro f
    exact U.names.property.2.1 (Context.namesOfLE_total (le_refl U) f)
  · intro q
    exact U.names.property.2.2.2.2 (Context.namesOfLE_quantity (le_refl U) q)

/-- Nested context inclusions compose using the same retained primitive names. -/
theorem Context.between_comp {U V W : Context P} (h : U ≤ V) (g : V ≤ W) :
    (Context.between h).arrow ≫ (Context.between g).arrow = (Context.between (h.trans g)).arrow := by
  change ((Context.between g).comp (Context.between h)).arrow = _
  apply arrow_eq_of_subst
  apply named_subst_comp
  · funext s
    apply W.names.property.1
    exact ((Context.namesOfLE_sort g _).trans (Context.namesOfLE_sort h s)).trans
      (Context.namesOfLE_sort (h.trans g) s).symm
  · intro f
    apply W.names.property.2.1
    exact ((Context.namesOfLE_total g _).trans (Context.namesOfLE_total h f)).trans
      (Context.namesOfLE_total (h.trans g) f).symm
  · intro q
    apply W.names.property.2.2.2.2
    exact ((Context.namesOfLE_quantity g _).trans (Context.namesOfLE_quantity h q)).trans
      (Context.namesOfLE_quantity (h.trans g) q).symm

/-- Restricting a supported program at two nested contexts commutes with the
name maps in the category of interpretations. -/
theorem Context.representativeSquare (i : Interpretation P Q) {U V : Context P} {X Y : Context Q}
    (h : U ≤ V) (g : X ≤ Y) (small : Supported i U X) (large : Supported i V Y) :
    (Context.between h).arrow ≫ (restrictedInterpretation i V Y large).arrow =
      (restrictedInterpretation i U X small).arrow ≫ (Context.between g).arrow := by
  change ((restrictedInterpretation i V Y large).comp (Context.between h)).arrow =
    ((Context.between g).comp (restrictedInterpretation i U X small)).arrow
  apply arrow_eq_of_subst
  apply subst_names_cancel Y.names
  change (Substitution.ofNames Y.names.val).comp
      ((restrictedPrograms i V Y large).comp (.ofNames (Context.namesOfLE h).val)) =
    (Substitution.ofNames Y.names.val).comp
      ((Substitution.ofNames (Context.namesOfLE g).val).comp (restrictedPrograms i U X small))
  rw [← subst_comp_assoc, ← restrictedPrograms_square, subst_comp_assoc,
    Context.namesOfLE_square, ← subst_comp_assoc, Context.namesOfLE_square,
    ← restrictedPrograms_square]

end SHIGURE.SemanticChanges.TensorTheory
