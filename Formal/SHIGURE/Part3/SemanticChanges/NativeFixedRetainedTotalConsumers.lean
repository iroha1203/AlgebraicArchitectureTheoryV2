import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedContexts

/-! # Raw shared derivations preserve the actual retained fixed fibers

The original representative and shared comparison-tree supports generate the
retained native pullback on every independently given model and map.
-/

universe u j h
noncomputable section
open CategoryTheory

namespace SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise

variable {k : Type u} [CommRing k]
variable {K P Q : TensorTheory.Presentation k}

/-- 元の共有primitive名を空Law shared theoryから含める。 -/
private def namedSharedInclusion {B : Presentation k}
    (sourceNames : Subsignature K.signature B.signature) (n : Subsignature K.signature P.signature) :
    Interpretation (sharedPrimitiveTheory sourceNames) P := sharedNameInterpretation sourceNames n

/-- The original shared preimage is a context of the internal lawless source, with the same selected theory and every original primitive name. -/
def rawSharedContext {B : Presentation k}
    (sourceNames : Subsignature K.signature B.signature) (n : Subsignature K.signature P.signature) (U : Context P) :
    Context (sharedPrimitiveTheory sourceNames) where
  selected := (retainedContext (K := K) n U).selected
  names := (retainedContext (K := K) n U).names
  lawName := (retainedContext (K := K) n U).lawName
  injectiveLaw := (retainedContext (K := K) n U).injectiveLaw
  law_eq l := nomatch (retainedContext (K := K) n U).lawName l

/-- Checked treeの結論両辺のsupportはその木のsupportに含まれる。
既存Valid.lawSupport_subsetはprivateなので、この小さいAPIが局所的に必要。
既存宣言を公開する方針なら、このhelperをその公開APIで置換できる。 -/
private theorem conclusion_support {P : Presentation k} {d : ProofTree P}
    {L : TensorLaw k P.signature} (checked : Valid P d L) :
    lawSupport P L ⊆ d.support := by
  cases checked <;> intro x hx <;> simp only [ProofTree.support, Set.mem_union]
  all_goals aesop

omit [CommRing k] in
/-- 型付きexpressionの両shapeを揃えたHEqはsupportの等式を与える。 -/
private theorem support_heq {P : Presentation k}
    {X Y X' Y' : TensorShape P.signature.SortType}
    {e : TensorExpression k P.signature X Y} {e' : TensorExpression k P.signature X' Y'}
    (hx : X = X') (hy : Y = Y') (he : HEq e e') :
    expressionSupport P e = expressionSupport P e' := by
  cases hx
  cases hy
  cases he
  rfl

/-- named totalのsupportは、そのtarget primitive名そのものを含む。 -/
private theorem named_total_support (sourceNames : Subsignature K.signature P.signature) (n : Subsignature K.signature Q.signature)
    (f : K.signature.Total) :
    Declaration.total (n.val.onTotal f) ∈ expressionSupport Q ((namedSharedInclusion (K := K) (B := P) sourceNames n).total f) := by
  have sameSupport := support_heq
    (congrArg (fun a : Arity Q.signature.SortType => TensorShape.arguments a.inputs) (n.val.totalArity f))
    (congrArg (fun a : Arity Q.signature.SortType => TensorShape.sort a.output) (n.val.totalArity f))
    (namedTotal (k := k) n.val f)
  change expressionSupport Q ((namedSharedInclusion (K := K) (B := P) sourceNames n).total f) =
    expressionSupport Q (TensorExpression.total (R := k) (n.val.onTotal f)) at sameSupport
  rw [sameSupport]
  exact Or.inr rfl

/-- named quantityも、そのtarget primitive名そのものをsupportに含む。 -/
private theorem named_quantity_support (sourceNames : Subsignature K.signature P.signature) (n : Subsignature K.signature Q.signature)
    (q : K.signature.Quantity) :
    Declaration.quantity (n.val.onQuantity q) ∈ expressionSupport Q ((namedSharedInclusion (K := K) (B := P) sourceNames n).quantity q) := by
  have sameSupport := support_heq
    (congrArg (fun a : Arity Q.signature.SortType => TensorShape.arguments a.inputs) (n.val.quantityArity q))
    (congrArg (fun a : Arity Q.signature.SortType => TensorShape.sort a.output) (n.val.quantityArity q))
    (namedQuantity (k := k) n.val q)
  change expressionSupport Q ((namedSharedInclusion (K := K) (B := P) sourceNames n).quantity q) =
    expressionSupport Q (TensorExpression.quantity (R := k) (n.val.onQuantity q)) at sameSupport
  rw [sameSupport]
  exact Or.inr rfl

/-- 元の共有比較のraw導出supportは、実preimage共有contextの単調性を導く。 -/
theorem retained_shared_context_le
    (i : Interpretation P Q)
    (nP : Subsignature K.signature P.signature) (nQ : Subsignature K.signature Q.signature)
    (U : Context P) (V : Context Q) (hi : Supported i U V)
    (w : ComparisonWitness (i.comp (namedSharedInclusion (K := K) (B := P) nP nP)) (namedSharedInclusion (K := K) (B := P) nP nQ))
    (trees : ComparisonSupported w (rawSharedContext (K := K) (B := P) nP nP U) V) :
    rawSharedContext (K := K) (B := P) nP nP U ≤ rawSharedContext (K := K) (B := P) nP nQ V := by
  intro d hd
  cases d with
  | sort s =>
    obtain ⟨t, rfl⟩ := hd
    have present := hi.sorts (U.readSort (nP.val.onSort t.val) t.property)
    rw [U.readSort_spec] at present
    have sortTriangle : i.onSort (nP.val.onSort t.val) = nQ.val.onSort t.val :=
      congrFun w.sorts t.val
    rw [sortTriangle] at present
    exact ⟨⟨t.val, present⟩, rfl⟩
  | total f =>
    obtain ⟨t, rfl⟩ := hd
    have inTree : Declaration.total (nQ.val.onTotal t.val) ∈ (w.total t.val).val.support :=
      conclusion_support (w.total t.val).property (Or.inr (named_total_support (K := K) nP nQ t.val))
    have present := trees.total t inTree
    exact ⟨⟨t.val, present⟩, rfl⟩
  | quantity q =>
    obtain ⟨t, rfl⟩ := hd
    have inTree : Declaration.quantity (nQ.val.onQuantity t.val) ∈ (w.quantity t.val).val.support :=
      conclusion_support (w.quantity t.val).property (Or.inr (named_quantity_support (K := K) nP nQ t.val))
    have present := trees.quantity t inTree
    exact ⟨⟨t.val, present⟩, rfl⟩
  | law l =>
    obtain ⟨a, _⟩ := hd
    exact nomatch a

/-- 元Dの2つの実preimage制限は、導出された包含に沿うnative pullbackで一致する。 -/
theorem retained_data_along_raw_shared
    (i : Interpretation P Q)
    (nP : Subsignature K.signature P.signature) (nQ : Subsignature K.signature Q.signature)
    (U : Context P) (V : Context Q) (hi : Supported i U V)
    (w : ComparisonWitness (i.comp (namedSharedInclusion (K := K) (B := P) nP nP)) (namedSharedInclusion (K := K) (B := P) nP nQ))
    (trees : ComparisonSupported w (rawSharedContext (K := K) (B := P) nP nP U) V)
    (R : CommAlgCat.{u} k) (D : TensorStructure R K.signature) :
    let h := retained_shared_context_le (K := K) i nP nQ U V hi w trees
    (TensorTheory.pullback (.ofNames (k := R) (Context.namesOfLE h).val)).obj
        (retainedData (K := K) nQ V R D) = retainedData (K := K) nP U R D := by
  let h := retained_shared_context_le (K := K) i nP nQ U V hi w trees
  have scalarNames :
      (Substitution.ofNames (k := R) (rawSharedContext (K := K) (B := P) nP nQ V).names.val).comp
          (.ofNames (Context.namesOfLE h).val) =
        .ofNames (rawSharedContext (K := K) (B := P) nP nP U).names.val := by
    have original := congrArg (fun t => Substitution.mapScalars t (algebraMap k R))
      (Context.namesOfLE_square (k := k) h)
    simpa only [mapScalars_comp_subst, mapScalars_names] using original
  have rows :
      TensorTheory.pullback (.ofNames (k := R) (rawSharedContext (K := K) (B := P) nP nQ V).names.val) ⋙
          TensorTheory.pullback (.ofNames (Context.namesOfLE h).val) =
        TensorTheory.pullback (.ofNames (rawSharedContext (K := K) (B := P) nP nP U).names.val) := by
    rw [TensorTheory.pullback_comp, scalarNames]
  exact Functor.congr_obj rows D

/-- 独立した任意のrestricted native fixed model全体。その像に限定しない。 -/
abbrev TargetFixedModels (n : Subsignature K.signature P.signature) (U : Context P)
    (R : CommAlgCat.{u} k) (D : TensorStructure R K.signature) :=
  FixedModels (retainedNames (K := K) n U) R (retainedData (K := K) n U R D)

end SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise

namespace SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise
open CategoryTheory
variable {k : Type u} [CommRing k]
variable {K P Q : TensorTheory.Presentation k}

omit [CommRing k] in
/-- 元のtyped name合成をプログラム合成に接続する。 -/
private theorem named_composition {A B C : Signature.{u}}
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
/-- 分離先のprivate retainedProgramsを参照せず、公開namesOfLE_squareから再取得する。 -/
private theorem retained_name_programs (n : Subsignature K.signature P.signature) (U : Context P) :
    (Substitution.ofNames (k := k) U.names.val).comp (.ofNames (retainedNames (K := K) n U).val) =
      (Substitution.ofNames n.val).comp (.ofNames (rawSharedContext (K := K) (B := P) n n U).names.val) := by
  calc
    _ = Substitution.ofNames (k := k) (n.val.comp (rawSharedContext (K := K) (B := P) n n U).names.val) := by
      unfold retainedNames
      exact Context.namesOfLE_square _
    _ = _ := (named_composition n.val (rawSharedContext (K := K) (B := P) n n U).names.val).symm

omit [CommRing k] in
/-- 分離先private ambientInsideを名指しせず、公開namesOfLE_sortからsort平方を得る。 -/
private theorem retained_name_sort (n : Subsignature K.signature P.signature) (U : Context P)
    (s : (rawSharedContext (K := K) (B := P) n n U).selected.signature.SortType) :
    U.names.val.onSort ((retainedNames (K := K) n U).val.onSort s) =
      n.val.onSort ((rawSharedContext (K := K) (B := P) n n U).names.val.onSort s) := by
  exact congrFun (congrArg Substitution.onSort (retained_name_programs (K := K) n U)) s

omit [CommRing k] in
/-- sort-map equalityに沿うプログラム輸送は、その宣言supportを変えない。 -/
private theorem transported_program_support {S : Type u} {Q : Presentation k}
    (a : Arity S) {f g : S → Q.signature.SortType} (hs : f = g)
    (e : TensorExpression k Q.signature (.arguments (a.inputs.map f)) (.sort (f a.output))) :
    expressionSupport Q (hs ▸ e) = expressionSupport Q e := by
  cases hs
  rfl

/-- 元の共有比較木の両結論から、restrictComparisonに渡す両Supportedを実生成する。 -/
private theorem original_shared_supported
    (i : Interpretation P Q)
    (nP : Subsignature K.signature P.signature) (nQ : Subsignature K.signature Q.signature)
    (U : Context P) (V : Context Q) (hi : Supported i U V)
    (w : ComparisonWitness (i.comp (namedSharedInclusion (K := K) (B := P) nP nP)) (namedSharedInclusion (K := K) (B := P) nP nQ))
    (trees : ComparisonSupported w (rawSharedContext (K := K) (B := P) nP nP U) V) :
    Supported (i.comp (namedSharedInclusion (K := K) (B := P) nP nP)) (rawSharedContext (K := K) (B := P) nP nP U) V ∧
      Supported (namedSharedInclusion (K := K) (B := P) nP nQ) (rawSharedContext (K := K) (B := P) nP nP U) V := by
  have leftSort (s : (rawSharedContext (K := K) (B := P) nP nP U).selected.signature.SortType) :
      Declaration.sort ((i.comp (namedSharedInclusion (K := K) (B := P) nP nP)).onSort
        ((rawSharedContext (K := K) (B := P) nP nP U).names.val.onSort s)) ∈ V.kept := by
    have present := hi.sorts ((retainedNames (K := K) nP U).val.onSort s)
    rw [retained_name_sort (K := K) nP U s] at present
    exact present
  constructor
  · constructor
    · exact leftSort
    · intro f d hd
      apply trees.total f
      apply conclusion_support (w.total ((rawSharedContext (K := K) (B := P) nP nP U).names.val.onTotal f)).property
      apply Or.inl
      simpa only [equation, transported_program_support] using hd
    · intro q d hd
      apply trees.quantity q
      apply conclusion_support (w.quantity ((rawSharedContext (K := K) (B := P) nP nP U).names.val.onQuantity q)).property
      apply Or.inl
      simpa only [equation, transported_program_support] using hd
    · intro l
      exact nomatch l
  · constructor
    · intro s
      have present := leftSort s
      rw [congrFun w.sorts ((rawSharedContext (K := K) (B := P) nP nP U).names.val.onSort s)] at present
      exact present
    · intro f d hd
      exact trees.total f
        (conclusion_support (w.total ((rawSharedContext (K := K) (B := P) nP nP U).names.val.onTotal f)).property (Or.inr hd))
    · intro q d hd
      exact trees.quantity q
        (conclusion_support (w.quantity ((rawSharedContext (K := K) (B := P) nP nP U).names.val.onQuantity q)).property (Or.inr hd))
    · intro l
      exact nomatch l

omit [CommRing k] in
/-- 公開expression_rename_injectiveにより、名前包含へのpostcomposeを消去する。
既存同等補題はTensorDeclarationContexts内でprivateなので直接参照しない。 -/
private theorem cancel_named_postcomposition {A B C : Signature.{u}} (n : Subsignature B C)
    {i j : Substitution k A B}
    (same : (Substitution.ofNames n.val).comp i = (Substitution.ofNames n.val).comp j) : i = j := by
  have sorts : i.onSort = j.onSort := by
    funext s
    exact n.property.1 (congrFun (congrArg Substitution.onSort same) s)
  apply subst_ext_pointwise (i := i) (j := j) sorts
  · intro f
    have field {a b : Substitution k A C} (e : a = b) (op : A.Total) :
        HEq (a.total op) (b.total op) := by
      cases e
      rfl
    have fields := field same f
    have li := (substitution_comp_total_heq i (.ofNames n.val) f).trans
      (heq_of_eq (Substitution.ofNames_expression n.val (i.total f)))
    have lj := (substitution_comp_total_heq j (.ofNames n.val) f).trans
      (heq_of_eq (Substitution.ofNames_expression n.val (j.total f)))
    exact expression_rename_injective n
      (congrArg (fun g => (TensorShape.arguments ((A.totalArity f).inputs.map g)).rename n.val.onSort) sorts)
      (congrArg (fun g => (TensorShape.sort (g (A.totalArity f).output)).rename n.val.onSort) sorts)
      (li.symm.trans (fields.trans lj))
  · intro q
    have field {a b : Substitution k A C} (e : a = b) (op : A.Quantity) :
        HEq (a.quantity op) (b.quantity op) := by
      cases e
      rfl
    have fields := field same q
    have li := (substitution_comp_quantity_heq i (.ofNames n.val) q).trans
      (heq_of_eq (Substitution.ofNames_expression n.val (i.quantity q)))
    have lj := (substitution_comp_quantity_heq j (.ofNames n.val) q).trans
      (heq_of_eq (Substitution.ofNames_expression n.val (j.quantity q)))
    exact expression_rename_injective n
      (congrArg (fun g => (TensorShape.arguments ((A.quantityArity q).inputs.map g)).rename n.val.onSort) sorts)
      (congrArg (fun g => (TensorShape.sort (g (A.quantityArity q).output)).rename n.val.onSort) sorts)
      (li.symm.trans (fields.trans lj))

/-- 空Lawの実retained sourceから選択presentationへの名前付き解釈。 -/
def retainedNameInterpretation (n : Subsignature K.signature P.signature) (U : Context P) :
    Interpretation (rawSharedContext (K := K) (B := P) n n U).selected U.selected where
  toSubstitution := Substitution.ofNames (retainedNames (K := K) n U).val
  lawProof l := nomatch l

/-- 同じtyped replacement programsを持つ解釈は、既存derivability商で同値。 -/
theorem equivalent_of_programs {A B : Presentation k} (i j : Interpretation A B)
    (same : i.toSubstitution = j.toSubstitution) : i.Equivalent j := by
  rcases i with ⟨si, li⟩
  rcases j with ⟨sj, lj⟩
  dsimp only at same
  cases same
  exact ⟨⟨rfl,
    fun _ => ⟨.leaf .refl (equation _ _), .refl _⟩,
    fun _ => ⟨.leaf .refl (equation _ _), .refl _⟩⟩⟩

/-- 名前付きモデルpullback後の忘却は、全native named reductそのもの。 -/
private theorem forget_named_model_pullback {A B : Presentation k} (i : Interpretation A B)
    (n : Subsignature A.signature B.signature)
    (programs : i.toSubstitution = Substitution.ofNames n.val) (R : CommAlgCat.{u} k) :
    modelPullback i R ⋙ (modelsProperty A R).ι = fixedReduct n R := by
  change (modelsProperty B R).ι ⋙ pullback (i.toSubstitution.mapScalars (algebraMap k R)) =
    (modelsProperty B R).ι ⋙ pullback (Substitution.ofNames (k := R) n.val)
  rw [programs, mapScalars_names]

/-- The original shared comparison trees generate the actual restricted program comparison before any native model functor is used. -/
theorem retained_raw_program_comparison
    (i : Interpretation P Q)
    (nP : Subsignature K.signature P.signature) (nQ : Subsignature K.signature Q.signature)
    (U : Context P) (V : Context Q) (hi : Supported i U V)
    (w : ComparisonWitness (i.comp (namedSharedInclusion (K := K) (B := P) nP nP)) (namedSharedInclusion (K := K) (B := P) nP nQ))
    (trees : ComparisonSupported w (rawSharedContext (K := K) (B := P) nP nP U) V) :
    let h := retained_shared_context_le (K := K) i nP nQ U V hi w trees
    ((restrictedInterpretation i U V hi).comp (retainedNameInterpretation (K := K) nP U)).Equivalent
      ((retainedNameInterpretation (K := K) nQ V).comp (Context.between h)) := by
  let C := rawSharedContext (K := K) (B := P) nP nP U
  let L := rawSharedContext (K := K) (B := P) nP nQ V
  let h := retained_shared_context_le (K := K) i nP nQ U V hi w trees
  let ri := restrictedInterpretation i U V hi
  let src := retainedNameInterpretation (K := K) nP U
  let tgt := retainedNameInterpretation (K := K) nQ V
  have supported := original_shared_supported (K := K) i nP nQ U V hi w trees
  let left := restrictedInterpretation (i.comp (namedSharedInclusion (K := K) (B := P) nP nP)) C V supported.1
  let right := restrictedInterpretation (namedSharedInclusion (K := K) (B := P) nP nQ) C V supported.2
  let restrictedWitness := restrictComparison w C V supported.1 supported.2 trees
  have leftPrograms : left.toSubstitution = (ri.comp src).toSubstitution := by
    apply cancel_named_postcomposition V.names
    calc
      _ = (i.toSubstitution.comp (Substitution.ofNames nP.val)).comp
          (.ofNames C.names.val) :=
        (restrictedPrograms_square (i.comp (namedSharedInclusion (K := K) (B := P) nP nP)) C V supported.1).symm
      _ = i.toSubstitution.comp ((Substitution.ofNames nP.val).comp (.ofNames C.names.val)) :=
        subst_comp_assoc (.ofNames C.names.val) (.ofNames nP.val) i.toSubstitution
      _ = i.toSubstitution.comp ((Substitution.ofNames U.names.val).comp
          (.ofNames (retainedNames (K := K) nP U).val)) := by rw [retained_name_programs (K := K) nP U]
      _ = (i.toSubstitution.comp (Substitution.ofNames U.names.val)).comp
          (.ofNames (retainedNames (K := K) nP U).val) :=
        (subst_comp_assoc (.ofNames (retainedNames (K := K) nP U).val) (.ofNames U.names.val) i.toSubstitution).symm
      _ = ((Substitution.ofNames V.names.val).comp ri.toSubstitution).comp
          (.ofNames (retainedNames (K := K) nP U).val) := by
        rw [restrictedPrograms_square i U V hi]
        rfl
      _ = _ := subst_comp_assoc (.ofNames (retainedNames (K := K) nP U).val) ri.toSubstitution (.ofNames V.names.val)
  have rightPrograms : right.toSubstitution = (tgt.comp (Context.between h)).toSubstitution := by
    apply cancel_named_postcomposition V.names
    calc
      _ = (Substitution.ofNames nQ.val).comp (.ofNames C.names.val) :=
        (restrictedPrograms_square (namedSharedInclusion (K := K) (B := P) nP nQ) C V supported.2).symm
      _ = (Substitution.ofNames nQ.val).comp
          ((Substitution.ofNames L.names.val).comp (.ofNames (Context.namesOfLE h).val)) := by
        rw [Context.namesOfLE_square h]
      _ = ((Substitution.ofNames nQ.val).comp (.ofNames L.names.val)).comp
          (.ofNames (Context.namesOfLE h).val) :=
        (subst_comp_assoc (.ofNames (Context.namesOfLE h).val) (.ofNames L.names.val) (.ofNames nQ.val)).symm
      _ = ((Substitution.ofNames V.names.val).comp (.ofNames (retainedNames (K := K) nQ V).val)).comp
          (.ofNames (Context.namesOfLE h).val) := by
        rw [retained_name_programs (K := K) nQ V]
        rfl
      _ = _ := subst_comp_assoc (.ofNames (Context.namesOfLE h).val)
        (.ofNames (retainedNames (K := K) nQ V).val) (.ofNames V.names.val)
  exact (interpretationSetoid _ _).trans
    ((interpretationSetoid _ _).symm (equivalent_of_programs left (ri.comp src) leftPrograms))
    ((interpretationSetoid _ _).trans ⟨restrictedWitness⟩
      (equivalent_of_programs right (tgt.comp (Context.between h)) rightPrograms))

/-- raw共有比較の実restrictから、全ての独立restricted models/H上のnative平方を導く。 -/
theorem retained_raw_pullback_square
    (i : Interpretation P Q)
    (nP : Subsignature K.signature P.signature) (nQ : Subsignature K.signature Q.signature)
    (U : Context P) (V : Context Q) (hi : Supported i U V)
    (w : ComparisonWitness (i.comp (namedSharedInclusion (K := K) (B := P) nP nP)) (namedSharedInclusion (K := K) (B := P) nP nQ))
    (trees : ComparisonSupported w (rawSharedContext (K := K) (B := P) nP nP U) V) (R : CommAlgCat.{u} k) :
    let h := retained_shared_context_le (K := K) i nP nQ U V hi w trees
    modelPullback (restrictedInterpretation i U V hi) R ⋙ fixedReduct (retainedNames (K := K) nP U) R =
      fixedReduct (retainedNames (K := K) nQ V) R ⋙
        TensorTheory.pullback (.ofNames (k := R) (Context.namesOfLE h).val) := by
  let C := rawSharedContext (K := K) (B := P) nP nP U
  let L := rawSharedContext (K := K) (B := P) nP nQ V
  let h := retained_shared_context_le (K := K) i nP nQ U V hi w trees
  let ri := restrictedInterpretation i U V hi
  let src := retainedNameInterpretation (K := K) nP U
  let tgt := retainedNameInterpretation (K := K) nQ V
  have nativeComparison : modelPullback (ri.comp src) R =
      modelPullback (tgt.comp (Context.between h)) R :=
    modelPullback_eq _ _ (retained_raw_program_comparison (K := K) i nP nQ U V hi w trees) R
  have forgetSrc := forget_named_model_pullback src (retainedNames (K := K) nP U) rfl R
  have forgetTgt := forget_named_model_pullback tgt (retainedNames (K := K) nQ V) rfl R
  have forgetBetween := forget_named_model_pullback (Context.between h) (Context.namesOfLE h) rfl R
  calc
    _ = (modelPullback ri R ⋙ modelPullback src R) ⋙ (modelsProperty C.selected R).ι := by
      rw [Functor.assoc, forgetSrc]
    _ = modelPullback (ri.comp src) R ⋙ (modelsProperty C.selected R).ι := by
      rw [modelPullback_comp]
    _ = modelPullback (tgt.comp (Context.between h)) R ⋙ (modelsProperty C.selected R).ι := by
      rw [nativeComparison]
    _ = modelPullback tgt R ⋙ (modelPullback (Context.between h) R ⋙
        (modelsProperty C.selected R).ι) := by rw [← modelPullback_comp, Functor.assoc]
    _ = modelPullback tgt R ⋙ ((modelsProperty L.selected R).ι ⋙
        TensorTheory.pullback (.ofNames (k := R) (Context.namesOfLE h).val)) := by
      rw [forgetBetween]
      rfl
    _ = (modelPullback tgt R ⋙ (modelsProperty L.selected R).ι) ⋙
        TensorTheory.pullback (.ofNames (k := R) (Context.namesOfLE h).val) := by
      rw [Functor.assoc]
    _ = _ := by
      change (modelPullback tgt R ⋙
          (modelsProperty (rawSharedContext (K := K) (B := Q) nQ nQ V).selected R).ι) ⋙
            TensorTheory.pullback (.ofNames (k := R) (Context.namesOfLE h).val) = _
      rw [forgetTgt]

end SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise

namespace SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise
open CategoryTheory
variable {k : Type u} [CommRing k] {K P Q : TensorTheory.Presentation k}

/-- Every independently given retained fixed model and H pull back along the raw supported interpretation; the actual shared data restrict along the derived inclusion. -/
def retainedFixedPullback
    (i : Interpretation P Q)
    (nP : Subsignature K.signature P.signature) (nQ : Subsignature K.signature Q.signature)
    (U : Context P) (V : Context Q) (hi : Supported i U V)
    (w : ComparisonWitness (i.comp (namedSharedInclusion (K := K) (B := P) nP nP)) (namedSharedInclusion (K := K) (B := P) nP nQ))
    (trees : ComparisonSupported w (rawSharedContext (K := K) (B := P) nP nP U) V)
    (R : CommAlgCat.{u} k) (D : TensorStructure R K.signature) :
    TargetFixedModels (K := K) nQ V R D ⥤ TargetFixedModels (K := K) nP U R D := by
  let h := retained_shared_context_le (K := K) i nP nQ U V hi w trees
  let M := TensorTheory.pullback (.ofNames (k := R) (Context.namesOfLE h).val)
  exact Functor.Fiber.inducedFunctor
    (F := Functor.Fiber.fiberInclusion ⋙ modelPullback (restrictedInterpretation i U V hi) R) (by
      change Functor.Fiber.fiberInclusion ⋙
          (modelPullback (restrictedInterpretation i U V hi) R ⋙ fixedReduct (retainedNames (K := K) nP U) R) = _
      rw [retained_raw_pullback_square (K := K) i nP nQ U V hi w trees R]
      rw [← Functor.assoc, Functor.Fiber.fiberInclusion_comp_eq_const]
      have constantSquare :
          (Functor.const (TargetFixedModels (K := K) nQ V R D)).obj (retainedData (K := K) nQ V R D) ⋙ M =
            (Functor.const (TargetFixedModels (K := K) nQ V R D)).obj
              (M.obj (retainedData (K := K) nQ V R D)) :=
        Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (M.map_id _))
      exact constantSquare.trans
        (congrArg ((Functor.const (TargetFixedModels (K := K) nQ V R D)).obj)
          (retained_data_along_raw_shared (K := K) i nP nQ U V hi w trees R D)))

/-- The constructed retained fixed pullback keeps the whole original native image on every independent model. -/
theorem retained_fixed_pullback_object
    (i : Interpretation P Q)
    (nP : Subsignature K.signature P.signature) (nQ : Subsignature K.signature Q.signature)
    (U : Context P) (V : Context Q) (hi : Supported i U V)
    (w : ComparisonWitness (i.comp (namedSharedInclusion (K := K) (B := P) nP nP)) (namedSharedInclusion (K := K) (B := P) nP nQ))
    (trees : ComparisonSupported w (rawSharedContext (K := K) (B := P) nP nP U) V)
    (R : CommAlgCat.{u} k) (D : TensorStructure R K.signature)
    (A : TargetFixedModels (K := K) nQ V R D) :
    ((retainedFixedPullback (K := K) i nP nQ U V hi w trees R D).obj A).val =
      (modelPullback (restrictedInterpretation i U V hi) R).obj A.val := rfl

/-- The constructed retained fixed pullback retains every original H, including noninvertible carrier maps. -/
theorem retained_fixed_pullback_map
    (i : Interpretation P Q)
    (nP : Subsignature K.signature P.signature) (nQ : Subsignature K.signature Q.signature)
    (U : Context P) (V : Context Q) (hi : Supported i U V)
    (w : ComparisonWitness (i.comp (namedSharedInclusion (K := K) (B := P) nP nP)) (namedSharedInclusion (K := K) (B := P) nP nQ))
    (trees : ComparisonSupported w (rawSharedContext (K := K) (B := P) nP nP U) V)
    (R : CommAlgCat.{u} k) (D : TensorStructure R K.signature)
    {A B : TargetFixedModels (K := K) nQ V R D} (H : A ⟶ B) :
    ((retainedFixedPullback (K := K) i nP nQ U V hi w trees R D).map H).val =
      (modelPullback (restrictedInterpretation i U V hi) R).map H.val := rfl
end SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise

namespace SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise
open CategoryTheory
universe v w
variable {k : Type u} [CommRing k] {P : Presentation k} {K : Signature.{u}}

/-- Whole original native maps reflect heterogeneous equality of maps in the existing fixed fiber. -/
private theorem fixed_native_hom_heq (n : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    (data : TensorStructure R K) {A B C D : FixedModels n R data} (ac : A = C) (bd : B = D)
    {f : A ⟶ B} {g : C ⟶ D} (maps : HEq f.val g.val) : HEq f g := by
  subst C
  subst D
  exact heq_of_eq (Subtype.ext (eq_of_heq maps))

/-- Forgetting only fiber proofs reflects equality of the actual fixed native functors. -/
theorem fixed_native_functor_eq {C : Type v} [Category.{w} C]
    (n : Subsignature K P.signature) (R : CommAlgCat.{u} k) (data : TensorStructure R K)
    {F G : C ⥤ FixedModels n R data}
    (same : F ⋙ Functor.Fiber.fiberInclusion = G ⋙ Functor.Fiber.fiberInclusion) : F = G := by
  have objects (X : C) : F.obj X = G.obj X := Subtype.ext (Functor.congr_obj same X)
  exact Functor.hext objects (fun X Y f => fixed_native_hom_heq n R data (objects X) (objects Y)
    (Functor.hcongr_hom same f))
end SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory Opposite TensorRealization
universe x
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (U : ChosenContextFamily ident)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i)) (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))
  (R : CommAlgCat.{u} k) (data : TensorStructure R K)

/-- Every original theory index retains every independently supplied model with its actual shared-preimage data fixed. -/
abbrev Models (i : J) := RetainedPointwise.TargetFixedModels
  (K := sharedPrimitiveTheory (names i)) (names i) (U.val i) R data

/-- Every original supported theory arrow acts on the full retained fixed fiber by the raw-derived native pullback. -/
def pullback {i l : J} (f : i ⟶ l) : Models ident U names R data l ⥤ Models ident U names R data i :=
  RetainedPointwise.retainedFixedPullback (K := sharedPrimitiveTheory (names i)) (A.rep f)
    (names i) (names l) (U.val i) (U.val l) (U.property.1.representative f) (kept f) (trees f) R data

/-- Forgetting the generated fixedness proofs retains exactly the original native restricted pullback on every model and H. -/
theorem pullback_forget {i l : J} (f : i ⟶ l) :
    pullback ident U names kept trees R data f ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ modelPullback
        (restrictedInterpretation (A.rep f) (U.val i) (U.val l) (U.property.1.representative f)) R := rfl

/-- The actual independent retained fixed fibers form a row on every original theory index, including the empty index category. -/
def rows : Jᵒᵖ ⥤ Cat where
  obj i := Cat.of (Models ident U names R data i.unop)
  map f := (pullback ident U names kept trees R data f.unop).toCatHom
  map_id i := by
    apply Cat.ext
    apply RetainedPointwise.fixed_native_functor_eq
      (RetainedPointwise.retainedNames (K := sharedPrimitiveTheory (names i.unop)) (names i.unop) (U.val i.unop)) R
      (RetainedPointwise.retainedData (K := sharedPrimitiveTheory (names i.unop)) (names i.unop) (U.val i.unop) R data)
    simp only [Functor.toCatHom_toFunctor, Cat.Hom.id_toFunctor]
    rw [pullback_forget, Functor.id_comp]
    have law := (chosenModels ident U R).map_id i
    simpa only [Cat.Hom.id_toFunctor, Functor.comp_id] using
      congrArg (fun F => Functor.Fiber.fiberInclusion ⋙ F.toFunctor) law
  map_comp {i l m} f g := by
    apply Cat.ext
    apply RetainedPointwise.fixed_native_functor_eq
      (RetainedPointwise.retainedNames (K := sharedPrimitiveTheory (names m.unop)) (names m.unop) (U.val m.unop)) R
      (RetainedPointwise.retainedData (K := sharedPrimitiveTheory (names m.unop)) (names m.unop) (U.val m.unop) R data)
    simp only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor]
    conv_lhs => rw [pullback_forget]
    conv_rhs => rw [Functor.assoc, pullback_forget, ← Functor.assoc, pullback_forget, Functor.assoc]
    have law := (chosenModels ident U R).map_comp f g
    simpa only [Cat.Hom.comp_toFunctor] using
      congrArg (fun F => Functor.Fiber.fiberInclusion ⋙ F.toFunctor) law

/-- The existing total category contains all independent retained fixed models and all their original shared-identity H. -/
abbrev Total := TotalCategory (rows ident U names kept trees R data).toPseudoFunctor'

/-- Independent index and retained whole fixed native model are exactly the actual total objects. -/
def objectEquiv : (Σ i : J, Models ident U names R data i) ≃ Total ident U names kept trees R data where
  toFun X := ⟨X.1,X.2⟩
  invFun X := ⟨X.base,X.fiber⟩
  left_inv X := by cases X; rfl
  right_inv X := by cases X; rfl

/-- Every original theory arrow and every independently given compatible fixed native H is exactly one actual total map. -/
def homEquiv (X Y : Total ident U names kept trees R data) :
    (Σ f : X.base ⟶ Y.base,
      (X.fiber ⟶ ((rows ident U names kept trees R data).map f.op).toFunctor.obj Y.fiber)) ≃ (X ⟶ Y) where
  toFun H := ⟨H.1,H.2⟩
  invFun H := ⟨H.base,H.fiber⟩
  left_inv H := by cases H; rfl
  right_inv H := by cases H; rfl

/-- The existing generic classifier retains every independent original endpoint theory/state comparison in both directions. -/
def comparisonEquiv (X Y : Arrow (Total ident U names kept trees R data)) :
    TotalComparison (rows ident U names kept trees R data).toPseudoFunctor' X.hom Y.hom ≃ (X ≅ Y) :=
  totalComparisonArrowIsoEquiv (rows ident U names kept trees R data).toPseudoFunctor' X.hom Y.hom
/-- The actual independent retained fixed row forgets only its fixedness proofs to the original native context row. -/
def forgetTransformation : rows ident U names kept trees R data ⟶ chosenModels ident U R where
  app i := (Functor.Fiber.fiberInclusion : Models ident U names R data i.unop ⥤ _).toCatHom
  naturality {i l} f := by
    apply Cat.ext
    change pullback ident U names kept trees R data f.unop ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ _
    exact pullback_forget ident U names kept trees R data f.unop

/-- Forgetting the actual retained fixed total category retains every independent object and every original native H. -/
def forgetTotal : Total ident U names kept trees R data ⥤
    TotalCategory (chosenModels ident U R).toPseudoFunctor' where
  obj Z := ⟨Z.base, Z.fiber.val⟩
  map {X Y} H := (NativeFixedReduct.canonicalOrdinaryMap (forgetTransformation ident U names kept trees R data)).map (X := X) (Y := Y) H
  map_id Z := (NativeFixedReduct.canonicalOrdinaryMap (forgetTransformation ident U names kept trees R data)).map_id Z
  map_comp H L := (NativeFixedReduct.canonicalOrdinaryMap (forgetTransformation ident U names kept trees R data)).map_comp H L

/-- The direct native object selector retains the entire original functor by
reflexivity, including every whole native map and both functor laws. -/
private theorem forgetTotal_eq_original :
    forgetTotal ident U names kept trees R data =
      NativeFixedReduct.canonicalOrdinaryMap (forgetTransformation ident U names kept trees R data) := rfl

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained

namespace SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise.Specified.RawPullbacks

variable {k : Type u} [CommRing k] {K : Signature.{u}}
variable {P Q : TensorTheory.Specified.Presentation k}

/-- The internal specified shared presentation has the original signature and empty Laws. -/
private abbrev lawless (K : Signature.{u}) : TensorTheory.Specified.Presentation k :=
  TensorTheory.Specified.RawShared.presentation K

/-- The original whole shared names induce the same names on the total primitive vocabulary. -/
private abbrev totalNamesFor (n : Subsignature K P.signature) :
    Subsignature (lawless (k := k) K).totalTheory.signature P.totalTheory.signature :=
  TensorTheory.Specified.totalNames (K := lawless K) n

/-- actual raw共有sourceへ型付けした保持Context。選択primitiveは既存preimageそのもの。 -/
def rawContext (n : Subsignature K P.signature) (U : TensorTheory.Specified.Context P) :
    TensorTheory.Specified.Context (lawless (k := k) K) where
  total := {
    selected := (RetainedPointwise.rawSharedContext (K := (lawless K).totalTheory) (B := P.totalTheory)
      (totalNamesFor n) (totalNamesFor n) U.total).selected
    names := (RetainedPointwise.rawSharedContext (K := (lawless K).totalTheory) (B := P.totalTheory)
      (totalNamesFor n) (totalNamesFor n) U.total).names
    lawName := PEmpty.elim
    injectiveLaw := fun {l _} _ => nomatch l
    law_eq l := nomatch l }
  relations := (RetainedPointwise.Specified.retainedContext (K := lawless K) n U).relations
  partials := (RetainedPointwise.Specified.retainedContext (K := lawless K) n U).partials
  relationInputs r s hs :=
    (RetainedPointwise.Specified.retainedContext (K := lawless K) n U).relationInputs r s hs
  partialInputs p s hs :=
    (RetainedPointwise.Specified.retainedContext (K := lawless K) n U).partialInputs p s hs
  partialOutput p :=
    (RetainedPointwise.Specified.retainedContext (K := lawless K) n U).partialOutput p

/-- 原program比較をpure lawless sourceの公開APIへfieldwiseに型付けする。 -/
private def totalWitness (i : TensorTheory.Specified.Interpretation P Q)
    (nP : Subsignature K P.signature) (nQ : Subsignature K Q.signature)
    (w : ComparisonWitness
      ((i.comp (TensorTheory.Specified.RawShared.inclusion nP)).program)
      ((TensorTheory.Specified.RawShared.inclusion nQ).program)) :
    ComparisonWitness
      (i.program.comp (sharedNameInterpretation (totalNamesFor nP) (totalNamesFor nP)))
      (sharedNameInterpretation (totalNamesFor nP) (totalNamesFor nQ)) where
  sorts := w.sorts
  total f := w.total f
  quantity q := w.quantity q

/-- 原木supportも、同じselected total names上でfieldwiseに読む。 -/
private def totalTrees (i : TensorTheory.Specified.Interpretation P Q)
    (nP : Subsignature K P.signature) (nQ : Subsignature K Q.signature)
    (U : TensorTheory.Specified.Context P) (V : TensorTheory.Specified.Context Q)
    (w : ComparisonWitness
      ((i.comp (TensorTheory.Specified.RawShared.inclusion nP)).program)
      ((TensorTheory.Specified.RawShared.inclusion nQ).program))
    (trees : ComparisonSupported w (rawContext nP U).total V.total) :
    ComparisonSupported (totalWitness i nP nQ w)
      (RetainedPointwise.rawSharedContext (K := (lawless K).totalTheory) (B := P.totalTheory) (totalNamesFor nP) (totalNamesFor nP) U.total)
      V.total where
  total f := trees.total f
  quantity q := trees.quantity q

/-- raw program supportと元relation/partial三角形が全指定preimageの包含を導く。 -/
theorem retained_shared_context_le
    (i : TensorTheory.Specified.Interpretation P Q)
    (nP : Subsignature K P.signature) (nQ : Subsignature K Q.signature)
    (U : TensorTheory.Specified.Context P) (V : TensorTheory.Specified.Context Q)
    (hi : TensorTheory.Specified.Supported i U V)
    (w : ComparisonWitness
      ((i.comp (TensorTheory.Specified.RawShared.inclusion nP)).program)
      ((TensorTheory.Specified.RawShared.inclusion nQ).program))
    (trees : ComparisonSupported w (rawContext nP U).total V.total)
    (keptRelations : ∀ r, i.relation (nP.val.onRel r) = nQ.val.onRel r)
    (keptPartials : ∀ p, i.partialOp (nP.val.onPartial p) = nQ.val.onPartial p) :
    rawContext nP U ≤ rawContext nQ V := by
  have totalLE := RetainedPointwise.retained_shared_context_le (K := (lawless K).totalTheory)
    i.program (totalNamesFor nP) (totalNamesFor nQ) U.total V.total hi.programs
    (totalWitness i nP nQ w) (totalTrees i nP nQ U V w trees)
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    cases d with
    | sort s => exact totalLE hd
    | total f => exact totalLE hd
    | quantity q => exact totalLE hd
    | law l => exact nomatch l
  · intro r hr
    have present := hi.relationNames ⟨nP.val.onRel r, hr⟩
    change i.relation (nP.val.onRel r) ∈ V.relations at present
    rw [keptRelations r] at present
    exact present
  · intro p hp
    have present := hi.partialNames ⟨nP.val.onPartial p, hp⟩
    change i.partialOp (nP.val.onPartial p) ∈ V.partials at present
    rw [keptPartials p] at present
    exact present

/-- 既存whole namesをactual rawContextのselected signatureで読む。 -/
private abbrev selectedNames (n : Subsignature K P.signature) (U : TensorTheory.Specified.Context P) :
    Subsignature (rawContext n U).selected.signature U.selected.signature :=
  RetainedPointwise.Specified.retainedNames (K := lawless K) n U

/-- typed input/outputの2つの等式から元のArity等式を回復する。 -/
private theorem arity_ext {A : Type u} {x y : Arity A}
    (inputs : x.inputs = y.inputs) (output : x.output = y.output) : x = y := by
  cases x
  cases y
  cases inputs
  cases output
  rfl

/-- Context.betweenの全name包含。独立したrelation/domain/value primitiveも保持する。 -/
def contextBetweenNames {A : TensorTheory.Specified.Presentation k}
    {C L : TensorTheory.Specified.Context A} (h : C ≤ L) :
    Subsignature C.selected.signature L.selected.signature := by
  let t := TensorTheory.Context.namesOfLE h.1
  let b := TensorTheory.Specified.Context.between h
  exact ⟨{
    onSort := t.val.onSort, onTotal := t.val.onTotal, onQuantity := t.val.onQuantity
    onRel := b.relation, onPartial := b.partialOp
    totalArity := t.val.totalArity, quantityArity := t.val.quantityArity
    relInputs := b.relationInputs
    partialArity p := arity_ext (b.partialInputs p) (b.partialOutput p) },
    t.property.1, t.property.2.1,
    (by
      intro x y e
      apply Subtype.val_injective
      change (b.relation x).val = (b.relation y).val
      exact congrArg (fun r : L.selected.Rel => r.val) e),
    (by
      intro x y e
      apply Subtype.val_injective
      change (b.partialOp x).val = (b.partialOp y).val
      exact congrArg (fun p : L.selected.Partial => p.val) e), t.property.2.2.2.2⟩

/-- pure公開named programと元のrelation/partial名から全指定包含を生成する。 -/
private def selectedInclusion (n : Subsignature K P.signature) (U : TensorTheory.Specified.Context P) :
    TensorTheory.Specified.Interpretation (rawContext n U).selected U.selected where
  program := RetainedPointwise.retainedNameInterpretation (K := (lawless K).totalTheory)
    (totalNamesFor n) U.total
  relation := (selectedNames n U).val.onRel
  partialOp := (selectedNames n U).val.onPartial
  relationInputs := (selectedNames n U).val.relInputs
  partialInputs p := congrArg Arity.inputs ((selectedNames n U).val.partialArity p)
  partialOutput p := congrArg Arity.output ((selectedNames n U).val.partialArity p)

/-- raw導出とname三角形だけから、全独立restricted native diagram/H上の平方を得る。 -/
theorem retained_raw_pullback_square
    (i : TensorTheory.Specified.Interpretation P Q)
    (nP : Subsignature K P.signature) (nQ : Subsignature K Q.signature)
    (U : TensorTheory.Specified.Context P) (V : TensorTheory.Specified.Context Q)
    (hi : TensorTheory.Specified.Supported i U V)
    (w : ComparisonWitness
      ((i.comp (TensorTheory.Specified.RawShared.inclusion nP)).program)
      ((TensorTheory.Specified.RawShared.inclusion nQ).program))
    (trees : ComparisonSupported w (rawContext nP U).total V.total)
    (keptRelations : ∀ r, i.relation (nP.val.onRel r) = nQ.val.onRel r)
    (keptPartials : ∀ p, i.partialOp (nP.val.onPartial p) = nQ.val.onPartial p)
    (R : CommAlgCat.{u} k) :
    let h := retained_shared_context_le i nP nQ U V hi w trees keptRelations keptPartials
    TensorTheory.Specified.pullback (TensorTheory.Specified.restrictRepresentative i U V hi) R ⋙
        TensorTheory.Specified.fixedReduct (selectedNames nP U) R =
      TensorTheory.Specified.fixedReduct (selectedNames nQ V) R ⋙
        domainPullback (TensorTheory.Specified.fixedNamesSubstitution (contextBetweenNames h) R) := by
  let C := rawContext nP U
  let L := rawContext nQ V
  let h := retained_shared_context_le i nP nQ U V hi w trees keptRelations keptPartials
  let ri := TensorTheory.Specified.restrictRepresentative i U V hi
  let src := selectedInclusion nP U
  let tgt := selectedInclusion nQ V
  let between := TensorTheory.Specified.Context.between h
  have programs : (ri.comp src).program.Equivalent (tgt.comp between).program := by
    exact RetainedPointwise.retained_raw_program_comparison (K := (lawless K).totalTheory)
      i.program (totalNamesFor nP) (totalNamesFor nQ) U.total V.total hi.programs
      (totalWitness i nP nQ w) (totalTrees i nP nQ U V w trees)
  have arrows : (ri.comp src).arrow = (tgt.comp between).arrow := by
    apply Quotient.sound
    refine ⟨programs, ?_, ?_⟩
    · funext r
      apply Subtype.ext
      exact keptRelations r.val
    · funext p
      apply Subtype.ext
      exact keptPartials p.val
  have forgetSrc := RetainedPointwise.Specified.forgetNamed src (selectedNames nP U) rfl rfl rfl R
  have forgetTgt := RetainedPointwise.Specified.forgetNamed tgt (selectedNames nQ V) rfl rfl rfl R
  have forgetBetween := RetainedPointwise.Specified.forgetNamed between (contextBetweenNames h) rfl rfl rfl R
  calc
    _ = (TensorTheory.Specified.pullback ri R ⋙ TensorTheory.Specified.pullback src R) ⋙
        (TensorTheory.Specified.modelProperty C.selected R).ι := by
      rw [Functor.assoc, forgetSrc]
    _ = TensorTheory.Specified.pullback (ri.comp src) R ⋙
        (TensorTheory.Specified.modelProperty C.selected R).ι := by
      rw [TensorTheory.Specified.theory_composition]
    _ = TensorTheory.Specified.pullback (tgt.comp between) R ⋙
        (TensorTheory.Specified.modelProperty C.selected R).ι := by
      rw [TensorTheory.Specified.pullback_of_arrow_eq _ _ arrows R]
    _ = TensorTheory.Specified.pullback tgt R ⋙
        (TensorTheory.Specified.pullback between R ⋙ (TensorTheory.Specified.modelProperty C.selected R).ι) := by
      rw [← TensorTheory.Specified.theory_composition, Functor.assoc]
    _ = TensorTheory.Specified.pullback tgt R ⋙ ((TensorTheory.Specified.modelProperty L.selected R).ι ⋙
        domainPullback (TensorTheory.Specified.fixedNamesSubstitution (contextBetweenNames h) R)) := by
      rw [forgetBetween]
      rfl
    _ = (TensorTheory.Specified.pullback tgt R ⋙ (TensorTheory.Specified.modelProperty L.selected R).ι) ⋙
        domainPullback (TensorTheory.Specified.fixedNamesSubstitution (contextBetweenNames h) R) := by
      rw [Functor.assoc]
    _ = _ := by rw [forgetTgt]


end SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise.Specified.RawPullbacks


namespace SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise.Specified.RawPullbacks
open CategoryTheory TensorRealization
variable {k : Type u} [CommRing k]

/-- 実SignatureNamesから既存native specified substitutionのdataを構成する。 -/
private def rawNamedSubstitution {R : Type u} {S T : Signature.{u}}
    (n : SignatureNames S T) : SpecifiedDomainSubstitution R S T where
  toSubstitution := Substitution.ofNames n
  relation := n.onRel
  partialOp := n.onPartial
  relationInputs := n.relInputs
  partialInputs p := congrArg Arity.inputs (n.partialArity p)
  partialOutput p := congrArg Arity.output (n.partialArity p)

/-- name-only total/quantityプログラム合成は、公開SignatureNames.compそのもの。 -/
private theorem compose_named_programs {R : Type u} [CommRing R]
    {S T W : Signature.{u}} (f : SignatureNames S T) (g : SignatureNames T W) :
    (Substitution.ofNames (k := R) g).comp (.ofNames f) = .ofNames (g.comp f) := by
  apply subst_ext_pointwise
    (i := (Substitution.ofNames (k := R) g).comp (.ofNames f))
    (j := Substitution.ofNames (k := R) (g.comp f)) rfl
  · intro op
    exact (comp_names_inner_total (.ofNames g) f op).trans
      ((RetainedPointwise.namedTotal g (f.onTotal op)).trans
        (RetainedPointwise.namedTotal (g.comp f) op).symm)
  · intro q
    exact (comp_names_inner_quantity (.ofNames g) f q).trans
      ((RetainedPointwise.namedQuantity g (f.onQuantity q)).trans
        (RetainedPointwise.namedQuantity (g.comp f) q).symm)

/-- 任意の元diagramで、二段のtyped name restrictionは合成name restrictionに等しい。 -/
theorem domainStructure_named_comp {R : Type u} [CommRing R]
    {S T W : Signature.{u}} (f : SignatureNames S T) (g : SignatureNames T W)
    (D : TensorDomainStructure.Diagrams R W) :
    domainStructure (rawNamedSubstitution (R := R) f)
        (domainStructure (rawNamedSubstitution (R := R) g) D) =
      domainStructure (rawNamedSubstitution (R := R) (g.comp f)) D := by
  let A := domainStructure (rawNamedSubstitution (R := R) f)
    (domainStructure (rawNamedSubstitution (R := R) g) D)
  let B := domainStructure (rawNamedSubstitution (R := R) (g.comp f)) D
  let js := Substitution.ofNames (k := R) g
  have totalData : A.toTensorStructure = B.toTensorStructure := by
    have rows : TensorTheory.pullback (Substitution.ofNames (k := R) g) ⋙
        TensorTheory.pullback (Substitution.ofNames (k := R) f) =
        TensorTheory.pullback (Substitution.ofNames (k := R) (g.comp f)) := by
      rw [TensorTheory.pullback_comp, compose_named_programs f g]
    exact Functor.congr_obj rows D.toTensorStructure
  have relations : A.rel = B.rel := by
    funext r
    apply Submodule.ext
    intro x
    exact iff_of_eq (congrArg (fun z => z ∈ D.rel (g.onRel (f.onRel r)))
      (TensorTheory.Specified.domainInputs_comp (S := S) D.toTensorStructure js f.onSort
        (f.relInputs r) (g.relInputs (f.onRel r)) ((g.comp f).relInputs r) x))
  have domains : A.dom = B.dom := by
    funext p
    apply Submodule.ext
    intro x
    exact iff_of_eq (congrArg (fun z => z ∈ D.dom (g.onPartial (f.onPartial p)))
      (TensorTheory.Specified.domainInputs_comp (S := S) D.toTensorStructure js f.onSort
        (congrArg Arity.inputs (f.partialArity p))
        (congrArg Arity.inputs (g.partialArity (f.onPartial p)))
        (congrArg Arity.inputs ((g.comp f).partialArity p)) x))
  refine domainData_ext totalData (heq_of_eq relations) (heq_of_eq domains) ?_
  apply domainValues_heq
    (X := fun p : S.Partial => InputTensor R A.carrier (S.partialArity p).inputs)
    (Y := fun p : S.Partial => (A.carrier (S.partialArity p).output : Type u))
    (v := A.partialValue) (w := B.partialValue) domains
  intro p x y hxy
  refine (TensorTheory.Specified.domainOutputTransport_comp D.carrier g.onSort
    (congrArg Arity.output (f.partialArity p))
    (congrArg Arity.output (g.partialArity (f.onPartial p))) _).trans ?_
  apply congrArg (fun z =>
    (eqToIso (congrArg D.carrier (congrArg Arity.output ((g.comp f).partialArity p)).symm)).hom z)
  apply congrArg (D.partialValue (g.onPartial (f.onPartial p)))
  apply Subtype.ext
  exact (TensorTheory.Specified.domainInputs_comp (S := S) D.toTensorStructure js f.onSort
    (congrArg Arity.inputs (f.partialArity p))
    (congrArg Arity.inputs (g.partialArity (f.onPartial p)))
    (congrArg Arity.inputs ((g.comp f).partialArity p)) x.val).trans (congrArg _ hxy)

/-- SignatureNamesのarity欄はproofなので、5つの元name mapで等式が決まる。 -/
private theorem signatureNames_ext {S T : Signature.{u}} {f g : SignatureNames S T}
    (sorts : f.onSort = g.onSort) (totals : f.onTotal = g.onTotal)
    (relations : f.onRel = g.onRel) (partials : f.onPartial = g.onPartial)
    (quantities : f.onQuantity = g.onQuantity) : f = g := by
  cases f
  cases g
  cases sorts
  cases totals
  cases relations
  cases partials
  cases quantities
  rfl

variable {K : Signature.{u}} {P Q : TensorTheory.Specified.Presentation k}

/-- 原Dの全relation/domain/valueを保持した実preimage間のdata合成等式。 -/
theorem retained_data_along_raw_shared
    (i : TensorTheory.Specified.Interpretation P Q)
    (nP : Subsignature K P.signature) (nQ : Subsignature K Q.signature)
    (U : TensorTheory.Specified.Context P) (V : TensorTheory.Specified.Context Q)
    (hi : TensorTheory.Specified.Supported i U V)
    (w : ComparisonWitness
      ((i.comp (TensorTheory.Specified.RawShared.inclusion nP)).program)
      ((TensorTheory.Specified.RawShared.inclusion nQ).program))
    (trees : ComparisonSupported w (rawContext nP U).total V.total)
    (keptRelations : ∀ r, i.relation (nP.val.onRel r) = nQ.val.onRel r)
    (keptPartials : ∀ p, i.partialOp (nP.val.onPartial p) = nQ.val.onPartial p)
    (R : CommAlgCat.{u} k) (D : TensorDomainStructure.Diagrams R K) :
    let h := retained_shared_context_le i nP nQ U V hi w trees keptRelations keptPartials
    (domainPullback (TensorTheory.Specified.fixedNamesSubstitution (contextBetweenNames h) R)).obj
        (RetainedPointwise.Specified.retainedData (K := lawless K) nQ V R D) =
      RetainedPointwise.Specified.retainedData (K := lawless K) nP U R D := by
  let C := rawContext nP U
  let L := rawContext nQ V
  let h := retained_shared_context_le i nP nQ U V hi w trees keptRelations keptPartials
  let between := contextBetweenNames h
  let mC := RetainedPointwise.Specified.sharedNames (K := lawless K) nP U
  let mL := RetainedPointwise.Specified.sharedNames (K := lawless K) nQ V
  have names : mL.val.comp between.val = mC.val := by
    apply signatureNames_ext
    · funext s
      exact TensorTheory.Context.namesOfLE_sort h.1 s
    · funext f
      exact TensorTheory.Context.namesOfLE_total h.1 f
    · rfl
    · rfl
    · funext q
      exact TensorTheory.Context.namesOfLE_quantity h.1 q
  change domainStructure (rawNamedSubstitution (R := R) between.val)
      (domainStructure (rawNamedSubstitution (R := R) mL.val) D) =
    domainStructure (rawNamedSubstitution (R := R) mC.val) D
  rw [domainStructure_named_comp, names]

end SHIGURE.SemanticChanges.TensorTheory.RetainedPointwise.Specified.RawPullbacks

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization
universe x v w
variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}

/-- Whole original specified native H reflect heterogeneous equality of the existing fixed-fiber arrows. -/
private theorem fixed_native_hom_heq (n : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    (data : TensorDomainStructure.Diagrams R K) {A B C D : FixedModels n R data} (ac : A = C) (bd : B = D)
    {f : A ⟶ B} {g : C ⟶ D} (maps : HEq f.val g.val) : HEq f g := by
  subst C
  subst D
  exact heq_of_eq (Subtype.ext (eq_of_heq maps))

/-- Forgetting fixedness proofs reflects the equality of the actual specified fixed native functors. -/
theorem fixed_native_functor_eq {C : Type v} [Category.{w} C]
    (n : Subsignature K P.signature) (R : CommAlgCat.{u} k) (data : TensorDomainStructure.Diagrams R K)
    {F G : C ⥤ FixedModels n R data}
    (same : F ⋙ Functor.Fiber.fiberInclusion = G ⋙ Functor.Fiber.fiberInclusion) : F = G := by
  have objects (X : C) : F.obj X = G.obj X := Subtype.ext (Functor.congr_obj same X)
  exact Functor.hext objects (fun X Y f => fixed_native_hom_heq n R data (objects X) (objects Y)
    (Functor.hcongr_hom same f))

section AllTheories
variable {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (data : TensorDomainStructure.Diagrams R K)

/-- Every independently supplied specified retained native model has its full actual shared-preimage data fixed. -/
abbrev Models (i : J) := FixedModels
  (RetainedPointwise.Specified.RawPullbacks.selectedNames (names i) (U.val i)) R
  (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K) (names i) (U.val i) R data)

/-- Every original supported arrow acts on the independent specified fixed fibers by the raw-derived native pullback. -/
def pullback {i l : J} (f : i ⟶ l) : Models A U names R data l ⥤ Models A U names R data i := by
  let h := RetainedPointwise.Specified.RawPullbacks.retained_shared_context_le
    (A.rep f) (names i) (names l) (U.val i) (U.val l) (U.property.representative f)
    (kept f) (trees f) (keptRelations f) (keptPartials f)
  let M := domainPullback (fixedNamesSubstitution
    (RetainedPointwise.Specified.RawPullbacks.contextBetweenNames h) R)
  exact Functor.Fiber.inducedFunctor
    (F := Functor.Fiber.fiberInclusion ⋙ Specified.pullback
      (restrictRepresentative (A.rep f) (U.val i) (U.val l) (U.property.representative f)) R) (by
      change Functor.Fiber.fiberInclusion ⋙
        (Specified.pullback (restrictRepresentative (A.rep f) (U.val i) (U.val l) (U.property.representative f)) R ⋙
          fixedReduct (RetainedPointwise.Specified.RawPullbacks.selectedNames (names i) (U.val i)) R) = _
      rw [RetainedPointwise.Specified.RawPullbacks.retained_raw_pullback_square
        (A.rep f) (names i) (names l) (U.val i) (U.val l) (U.property.representative f)
        (kept f) (trees f) (keptRelations f) (keptPartials f) R]
      rw [← Functor.assoc, Functor.Fiber.fiberInclusion_comp_eq_const]
      have constantSquare :
          (Functor.const (Models A U names R data l)).obj
              (RetainedPointwise.Specified.retainedData (K := RawShared.presentation K) (names l) (U.val l) R data) ⋙ M =
            (Functor.const (Models A U names R data l)).obj
              (M.obj (RetainedPointwise.Specified.retainedData (K := RawShared.presentation K) (names l) (U.val l) R data)) :=
        Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (M.map_id _))
      exact constantSquare.trans (congrArg ((Functor.const (Models A U names R data l)).obj)
        (RetainedPointwise.Specified.RawPullbacks.retained_data_along_raw_shared
          (A.rep f) (names i) (names l) (U.val i) (U.val l) (U.property.representative f)
          (kept f) (trees f) (keptRelations f) (keptPartials f) R data)))

/-- Every original model and H has exactly its original native specified pullback after forgetting only fixedness proofs. -/
theorem pullback_forget {i l : J} (f : i ⟶ l) :
    pullback A U names kept trees keptRelations keptPartials R data f ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ Specified.pullback
        (restrictRepresentative (A.rep f) (U.val i) (U.val l) (U.property.representative f)) R := rfl

/-- The independent specified retained fixed fibers form the existing ordinary native row on all original indices. -/
def rows : Jᵒᵖ ⥤ Cat where
  obj i := Cat.of (Models A U names R data i.unop)
  map f := (pullback A U names kept trees keptRelations keptPartials R data f.unop).toCatHom
  map_id i := by
    apply Cat.ext
    apply fixed_native_functor_eq
      (RetainedPointwise.Specified.RawPullbacks.selectedNames (names i.unop) (U.val i.unop)) R
      (RetainedPointwise.Specified.retainedData (K := RawShared.presentation K) (names i.unop) (U.val i.unop) R data)
    simp only [Functor.toCatHom_toFunctor, Cat.Hom.id_toFunctor]
    rw [pullback_forget, Functor.id_comp]
    have law := (chosenModels A U R).map_id i
    simpa only [Cat.Hom.id_toFunctor, Functor.comp_id] using
      congrArg (fun F => Functor.Fiber.fiberInclusion ⋙ F.toFunctor) law
  map_comp {i l m} f g := by
    apply Cat.ext
    apply fixed_native_functor_eq
      (RetainedPointwise.Specified.RawPullbacks.selectedNames (names m.unop) (U.val m.unop)) R
      (RetainedPointwise.Specified.retainedData (K := RawShared.presentation K) (names m.unop) (U.val m.unop) R data)
    simp only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor]
    conv_lhs => rw [pullback_forget]
    conv_rhs => rw [Functor.assoc, pullback_forget, ← Functor.assoc, pullback_forget, Functor.assoc]
    have law := (chosenModels A U R).map_comp f g
    simpa only [Cat.Hom.comp_toFunctor] using
      congrArg (fun F => Functor.Fiber.fiberInclusion ⋙ F.toFunctor) law

/-- The actual total category retains all independently given specified fixed models and all compatible shared-identity native H. -/
abbrev Total := TotalCategory (rows A U names kept trees keptRelations keptPartials R data).toPseudoFunctor'

/-- Every independently given original index and specified fixed native model is exactly one total object, in both directions. -/
def objectEquiv : (Σ i : J, Models A U names R data i) ≃ Total A U names kept trees keptRelations keptPartials R data where
  toFun X := ⟨X.1,X.2⟩
  invFun X := ⟨X.base,X.fiber⟩
  left_inv X := by cases X; rfl
  right_inv X := by cases X; rfl

/-- Every original translation arrow and native whole fixed H is exactly one actual total morphism, in both directions. -/
def homEquiv (X Y : Total A U names kept trees keptRelations keptPartials R data) :
    (Σ f : X.base ⟶ Y.base,
      (X.fiber ⟶ ((rows A U names kept trees keptRelations keptPartials R data).map f.op).toFunctor.obj Y.fiber)) ≃ (X ⟶ Y) where
  toFun H := ⟨H.1,H.2⟩
  invFun H := ⟨H.base,H.fiber⟩
  left_inv H := by cases H; rfl
  right_inv H := by cases H; rfl

/-- The original generic classifier preserves every independent endpoint theory/state comparison of these actual specified fixed total arrows. -/
def comparisonEquiv (X Y : Arrow (Total A U names kept trees keptRelations keptPartials R data)) :
    TotalComparison (rows A U names kept trees keptRelations keptPartials R data).toPseudoFunctor' X.hom Y.hom ≃ (X ≅ Y) :=
  totalComparisonArrowIsoEquiv (rows A U names kept trees keptRelations keptPartials R data).toPseudoFunctor' X.hom Y.hom
/-- Every independent retained specified fixed object/H forgets to its same
native chosen-context object/H, with no relation or domain data removed. -/
def forgetTransformation : rows A U names kept trees keptRelations keptPartials R data ⟶
    chosenModels A U R where
  app i := (Functor.Fiber.fiberInclusion : Models A U names R data i.unop ⥤ _).toCatHom
  naturality {i l} f := by
    apply Cat.ext
    change pullback A U names kept trees keptRelations keptPartials R data f.unop ⋙
      Functor.Fiber.fiberInclusion = Functor.Fiber.fiberInclusion ⋙ _
    exact pullback_forget A U names kept trees keptRelations keptPartials R data f.unop

/-- The existing generic CoGrothendieck map forgets only retained fixedness proofs. -/
def forgetTotal : Total A U names kept trees keptRelations keptPartials R data ⥤
    TotalCategory (chosenModels A U R).toPseudoFunctor' where
  obj Z := ⟨Z.base, Z.fiber.val⟩
  map {X Y} H := (NativeFixedReduct.canonicalOrdinaryMap (forgetTransformation A U names kept trees keptRelations keptPartials R data)).map (X := X) (Y := Y) H
  map_id Z := (NativeFixedReduct.canonicalOrdinaryMap (forgetTransformation A U names kept trees keptRelations keptPartials R data)).map_id Z
  map_comp H L := (NativeFixedReduct.canonicalOrdinaryMap (forgetTransformation A U names kept trees keptRelations keptPartials R data)).map_comp H L

/-- The direct native object selector retains the entire original functor by
reflexivity, including every whole native map and both functor laws. -/
private theorem forgetTotal_eq_original :
    forgetTotal A U names kept trees keptRelations keptPartials R data =
      NativeFixedReduct.canonicalOrdinaryMap (forgetTransformation A U names kept trees keptRelations keptPartials R data) := rfl

end AllTheories
end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory

/-- Cat equality transport is the ordinary functor equality transport at every component. -/
private theorem cat_transport_functor {C D : Cat} {F G : C ⟶ D} (e : F = G) (X : C) :
    (eqToHom e).toNatTrans.app X = (eqToHom (congrArg Cat.Hom.toFunctor e)).app X := by
  cases e
  rfl

/-- An abstract forgetful functor reads a component transport along whole functor equalities without opening their proofs. -/
private theorem map_transport_component_heq {C D E : Type*} [Category C] [Category D] [Category E]
    (Q : D ⥤ E) {F G : C ⥤ D} {L M : C ⥤ E}
    (left : F ⋙ Q = L) (right : G ⋙ Q = M) (e : F = G) (native : L = M) (X : C) :
    HEq (Q.map ((eqToHom e).app X)) ((eqToHom native).app X) := by
  subst L
  subst M
  cases e
  have loop : native = rfl := Subsingleton.elim _ _
  cases loop
  exact heq_of_eq (Q.map_id (F.obj X))

/-- Precomposition of an abstract equality transport reads the same original component. -/
private theorem precomp_transport_component_heq {C D E : Type*} [Category C] [Category D] [Category E]
    (I : C ⥤ D) {L M : D ⥤ E} (e : L = M) (X : C) :
    HEq ((eqToHom (congrArg (fun H => I ⋙ H) e)).app X) ((eqToHom e).app (I.obj X)) := by
  cases e
  rfl

/-- The complete component transport and equality of its typed native readouts are proved before substituting concrete models. -/
theorem combined_transport_native {C T : Cat} {D E : Type*}
    [Category D] [Category E] (I : C ⥤ D) (Q : T ⥤ E)
    {F G : C ⟶ T} {L M : D ⥤ E} (eCat : F = G) (native : L = M)
    (left : F.toFunctor ⋙ Q = I ⋙ L) (right : G.toFunctor ⋙ Q = I ⋙ M) (Y : C)
    {P Z : E} (a b : P ⟶ Z)
    (readLeft : HEq a (Q.map ((eqToHom eCat).toNatTrans.app Y)))
    (readRight : HEq b ((eqToHom native).app (I.obj Y))) : a = b := by
  have calculation : HEq (Q.map ((eqToHom eCat).toNatTrans.app Y))
      ((eqToHom native).app (I.obj Y)) := by
    rw [cat_transport_functor]
    have fixed : F.toFunctor = G.toFunctor := congrArg Cat.Hom.toFunctor eCat
    have mapped := map_transport_component_heq Q left right fixed
      (congrArg (fun H => I ⋙ H) native) Y
    have original := precomp_transport_component_heq I native Y
    exact mapped.trans original
  exact eq_of_heq (readLeft.trans (calculation.trans readRight.symm))

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained



namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory

/-- Forgetting the component of a fixed coefficient square gives the native
component when each of the four fixed functors has the indicated native readout. -/
theorem coefficientCell_forget
    {CR DR CS DS : Cat} {C₀ D₀ C₁ D₁ : Type*}
    [Category C₀] [Category D₀] [Category C₁] [Category D₁]
    (pR : CR ⟶ DR) (pS : CS ⟶ DS) (bc : CR ⟶ CS) (bd : DR ⟶ DS)
    (iCR : CR ⥤ C₀) (iDR : DR ⥤ D₀) (iCS : CS ⥤ C₁) (iDS : DS ⥤ D₁)
    (p₀ : C₀ ⥤ D₀) (p₁ : C₁ ⥤ D₁) (c₀ : C₀ ⥤ C₁) (c₁ : D₀ ⥤ D₁)
    (fixed : pR ≫ bd = bc ≫ pS) (native : p₀ ⋙ c₁ = c₀ ⋙ p₁)
    (hpR : pR.toFunctor ⋙ iDR = iCR ⋙ p₀)
    (hpS : pS.toFunctor ⋙ iDS = iCS ⋙ p₁)
    (hbc : bc.toFunctor ⋙ iCS = iCR ⋙ c₀)
    (hbd : bd.toFunctor ⋙ iDS = iDR ⋙ c₁)
    (Y : CR) :
    HEq (iDS.map ((Cat.Hom.toNatIso (eqToIso fixed)).hom.app Y))
      ((eqToIso native).hom.app (iCR.obj Y)) := by
  have left : (pR ≫ bd).toFunctor ⋙ iDS = iCR ⋙ (p₀ ⋙ c₁) := by
    rw [Cat.Hom.comp_toFunctor, Functor.assoc, hbd, ← Functor.assoc, hpR, Functor.assoc]
  have right : (bc ≫ pS).toFunctor ⋙ iDS = iCR ⋙ (c₀ ⋙ p₁) := by
    rw [Cat.Hom.comp_toFunctor, Functor.assoc, hpS, ← Functor.assoc, hbc, Functor.assoc]
  change HEq (iDS.map ((eqToHom fixed).toNatTrans.app Y))
    ((eqToHom native).app (iCR.obj Y))
  rw [Cat.Hom₂.eqToHom_toNatTrans]
  exact (map_transport_component_heq iDS left right (congrArg Cat.Hom.toFunctor fixed)
    (congrArg (fun H => iCR ⋙ H) native) Y).trans
      (precomp_transport_component_heq iCR native Y)

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory Opposite
universe uE vE jE hE



/-- The existing ordinary map is the whole edge with its original native state
and the single equality transport read by ordinaryTotalMap_fiber. -/
theorem ordinaryMap_as_edge
    {I : Type jE} [Category.{hE} I] {F G : Iᵒᵖ ⥤ Cat.{vE,uE}}
    (α : F ⟶ G) {X Y : TotalCategory F.toPseudoFunctor'} (H : X ⟶ Y) :
    (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map H =
      (⟨H.base, (α.app (op X.base)).toFunctor.map H.fiber ≫
        eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor
          (α.naturality H.base.op)) Y.fiber)⟩ :
        (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).obj X ⟶
          (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).obj Y) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  exact ordinaryTotalMap_fiber α H

/-- A component map readout determines the whole ordinary image of an edge
whose endpoint transport comes from its original pointwise square. The final
endpoint equality is arbitrary: proof irrelevance identifies its transport. -/
theorem ordinaryMap_transported_edge
    {I : Type jE} [Category.{hE} I] {F G : Iᵒᵖ ⥤ Cat.{vE,uE}}
    (α : F ⟶ G) {i l : I} (f : i ⟶ l)
    (A Z : F.obj (op i)) (B : F.obj (op l))
    (e : Z = (F.map f.op).toFunctor.obj B) (m : A ⟶ Z)
    (native : (α.app (op i)).toFunctor.obj A ⟶ (α.app (op i)).toFunctor.obj Z)
    (readout : (α.app (op i)).toFunctor.map m = native)
    (endpoint : (α.app (op i)).toFunctor.obj Z =
      (G.map f.op).toFunctor.obj ((α.app (op l)).toFunctor.obj B)) :
    (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map
        (⟨f, m ≫ eqToHom e⟩ : (⟨i,A⟩ : TotalCategory F.toPseudoFunctor') ⟶ ⟨l,B⟩) =
      (⟨f, native ≫ eqToHom endpoint⟩ :
        (⟨i,(α.app (op i)).toFunctor.obj A⟩ : TotalCategory G.toPseudoFunctor') ⟶
          ⟨l,(α.app (op l)).toFunctor.obj B⟩) := by
  have states :
      (α.app (op i)).toFunctor.map (m ≫ eqToHom e) ≫
          eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor (α.naturality f.op)) B) =
        native ≫ eqToHom endpoint := by
    simp only [Functor.map_comp, eqToHom_map, readout, Category.assoc, eqToHom_trans]
  refine (ordinaryMap_as_edge α
    (⟨f, m ≫ eqToHom e⟩ : (⟨i,A⟩ : TotalCategory F.toPseudoFunctor') ⟶ ⟨l,B⟩)).trans ?_
  exact congrArg
    (fun state : (α.app (op i)).toFunctor.obj A ⟶
        (G.map f.op).toFunctor.obj ((α.app (op l)).toFunctor.obj B) =>
      (⟨f,state⟩ :
        (⟨i,(α.app (op i)).toFunctor.obj A⟩ : TotalCategory G.toPseudoFunctor') ⟶
          ⟨l,(α.app (op l)).toFunctor.obj B⟩)) states

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe v

/-- Faithful component functors reflect the whole existing CoGrothendieck map:
the base is unchanged and the naturality isomorphism cancels on the state. -/
theorem ordinaryTotalMap_faithful
    {I : Type j} [Category.{h} I] {F G : Iᵒᵖ ⥤ Cat.{v,u}}
    (α : F ⟶ G) (componentFaithful : ∀ i, (α.app i).toFunctor.Faithful) :
    (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).Faithful := by
  constructor
  intro X Y H K same
  have base : H.base = K.base :=
    congrArg (fun a => a.base) same
  rcases H with ⟨f, h⟩
  rcases K with ⟨g, k⟩
  dsimp only at base
  subst g
  letI := componentFaithful (op X.base)
  have mapped :
      (α.app (op X.base)).toFunctor.map h ≫
          ((ordinaryChange α).naturality f.op.toLoc).hom.toNatTrans.app Y.fiber =
        (α.app (op X.base)).toFunctor.map k ≫
          ((ordinaryChange α).naturality f.op.toLoc).hom.toNatTrans.app Y.fiber := by
    simpa only [eqToHom_refl, Category.comp_id] using
      (Pseudofunctor.CoGrothendieck.Hom.congr same)
  have states : h = k := (α.app (op X.base)).toFunctor.map_injective
    ((cancel_mono (((ordinaryChange α).naturality f.op.toLoc).hom.toNatTrans.app Y.fiber)).mp mapped)
  cases states
  rfl

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory Opposite
universe uLE vLE jLE hLE

/-- The existing whole ordinary map has literal source and target records
before any native model, row or fixedness proof is instantiated. -/
theorem ordinaryMap_as_literal_edge
    {I : Type jLE} [Category.{hLE} I] {F G : Iᵒᵖ ⥤ Cat.{vLE,uLE}}
    (α : F ⟶ G) {X Y : TotalCategory F.toPseudoFunctor'} (H : X ⟶ Y) :
    (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map H =
      (⟨H.base, (α.app (op X.base)).toFunctor.map H.fiber ≫
        eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor
          (α.naturality H.base.op)) Y.fiber)⟩ :
        (⟨X.base, (α.app (op X.base)).toFunctor.obj X.fiber⟩ :
          TotalCategory G.toPseudoFunctor') ⟶
        (⟨Y.base, (α.app (op Y.base)).toFunctor.obj Y.fiber⟩ :
          TotalCategory G.toPseudoFunctor')) :=
  ordinaryMap_as_edge α H

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory Opposite TensorRealization
universe xObj
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,xObj} A)
  (U : ChosenContextFamily ident)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))

/-- Forgetting the generated shared-fiber property reads the original whole
native object, retaining its original index and its entire native model. -/
theorem forgetTotal_obj (R : CommAlgCat.{u} k) (data : TensorStructure R K)
    (X : Total ident U names (@kept) (@trees) R data) :
    (forgetTotal ident U names (@kept) (@trees) R data).obj X =
      (⟨X.base, X.fiber.val⟩ : TotalCategory (chosenModels ident U R).toPseudoFunctor') := by
  rcases X with ⟨i, M⟩
  rfl

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
