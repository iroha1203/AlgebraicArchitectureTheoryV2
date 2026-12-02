import Formal.SHIGURE.Part3.SemanticChanges.FixedDeclarationContexts

/-! # Names of a comparison presentation under declaration restriction

The fixed names of the smaller source form their inverse image in the common
vocabulary. The target retains those names and may retain additional fixed
declarations. Every comparison variable keeps its original source position.
-/

open SHIGURE.DeclarationContext.Selected
open SHIGURE.SemanticChanges.TheoryPresentationData

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.ComparisonContext

section Fixed

variable {F : Signature.{u}} {P : PrimitivePresentation.{u}} (n : SignatureNames F P.signature)
    (U : DeclarationContext P)

/-- Pulling back a retained primitive operation retains every sort in its profile. -/
private theorem fixedOperationSorts (op : Operation F)
    (kept : Declaration.ofOperation (n.operation op) ∈ U.declarations) :
    Declaration.sorts (P := fixedPresentation F) (op.arity.output :: op.arity.inputs) ⊆
      fixedName n ⁻¹' U.declarations := by
  rintro _ ⟨s, member, rfl⟩
  apply U.closed kept (Declaration.operationSorts_subset_dependsOn _ ?_)
  apply Declaration.sort_mem_sorts
  have shape := congrArg (fun a : Arity P.signature.SortType => a.output :: a.inputs)
    (n.operationArity op)
  change n.onSort s ∈ (fun a : Arity _ => a.output :: a.inputs) (n.operation op).arity
  rw [← shape]
  exact List.mem_map_of_mem (f := n.onSort) member

/-- A basic context may remove fixed declarations. Its actual retained fixed
reduct is the inverse image of the context under the closed fixed embedding. -/
def fixedContext : DeclarationContext (fixedPresentation F) where
  declarations := fixedName n ⁻¹' U.declarations
  closed := by
    intro a ha
    cases a with
    | sort s => exact Set.empty_subset _
    | total x => exact fixedOperationSorts n U (.total x) ha
    | quantity x => exact fixedOperationSorts n U (.quantity x) ha
    | relation r =>
      rintro _ ⟨s, member, rfl⟩
      apply DeclarationContext.relationInputs _ ha
      apply Declaration.sort_mem_sorts
      exact n.relInputs r ▸ List.mem_map_of_mem member
    | partialOp x =>
      intro d member
      rcases member with profile | extra
      · exact fixedOperationSorts n U (.partialOp x) ha profile
      · exact False.elim extra
    | law n => exact nomatch n

/-- The selected fixed subsignature is the existing Part I Selected
signature of the actual retained fixed declaration context. -/
private abbrev fixedSignature :=
  DeclarationContext.Selected.signature (fixedContext n U)

/-- Selecting the sorts of a fixed profile commutes with its inclusion in the larger signature. -/
private theorem mappedFixedContext (Γ : List F.SortType)
    (keep : Declaration.sorts Γ ⊆ (fixedContext n U).declarations)
    (Δ : List P.signature.SortType) (kept : Declaration.sorts Δ ⊆ U.declarations)
    (shape : Γ.map n.onSort = Δ) :
    (context Γ keep).map (fun s : SortName (fixedContext n U) =>
      (⟨n.onSort s.val, s.property⟩ : SortName U)) =
      context Δ kept := by
  apply List.map_injective_iff.2 Subtype.val_injective
  rw [List.map_map, map_context]
  change (context (U := fixedContext n U) Γ keep).map
    (n.onSort ∘ (Subtype.val : SortName (fixedContext n U) → F.SortType)) = Δ
  rw [← List.map_map, map_context, shape]

/-- The lifted fixed input and output profiles name the actual arity of the ambient operation. -/
private theorem mappedFixedArity (op : Operation F)
    (keep : Declaration.ofOperation op ∈ (fixedContext n U).declarations)
    (kept : Declaration.ofOperation (n.operation op) ∈ U.declarations) :
    (⟨(arity (U := fixedContext n U) op keep).inputs.map (fun s : SortName (fixedContext n U) =>
      (⟨n.onSort s.val, s.property⟩ : SortName U)),
      ⟨n.onSort (arity (U := fixedContext n U) op keep).output.val, (arity (U := fixedContext n U) op keep).output.property⟩⟩ :
      Arity (SortName U)) = arity (U := U) (n.operation op) kept :=
  congrArg₂ Arity.mk (mappedFixedContext n U _ _ _ _ (congrArg Arity.inputs (n.operationArity op)))
    (Subtype.ext (congrArg Arity.output (n.operationArity op)))

/-- The actual closed embedding of the selected fixed reduct into the
selected theory signature, retaining every original primitive name. -/
def fixedNames :
    SignatureNames (fixedSignature n U) (DeclarationContext.Selected.signature U) where
  onSort s := ⟨n.onSort s.val, s.property⟩
  onTotal f := ⟨n.onTotal f.val, f.property⟩
  onRel r := ⟨n.onRel r.val, r.property⟩
  onPartial p := ⟨n.onPartial p.val, p.property⟩
  onQuantity q := ⟨n.onQuantity q.val, q.property⟩
  totalArity x := mappedFixedArity n U (.total x.val) x.property x.property
  relInputs r := mappedFixedContext n U _ _ _ _ (n.relInputs r.val)
  partialArity x := mappedFixedArity n U (.partialOp x.val) x.property x.property
  quantityArity x := mappedFixedArity n U (.quantity x.val) x.property x.property

/-- Selecting genuine fixed embeddings retains injectivity of all name families. -/
theorem fixedNames_isInclusion (closed : n.IsInclusion) :
    (fixedNames n U).IsInclusion := by
  obtain ⟨hs, ht, hr, hp, hq⟩ := closed
  exact ⟨fun _ _ e => Subtype.ext (hs (congrArg Subtype.val e)),
    fun _ _ e => Subtype.ext (ht (congrArg Subtype.val e)), fun _ _ e => Subtype.ext (hr (congrArg Subtype.val e)),
    fun _ _ e => Subtype.ext (hp (congrArg Subtype.val e)), fun _ _ e => Subtype.ext (hq (congrArg Subtype.val e))⟩

end Fixed

variable {P Q : PrimitivePresentation.{u}} {S : SharedSignature P.signature Q.signature}
  {u₀ : Interpretation P.theory Q.theory}

/-- A pair of endpoint contexts retains the original translation trees and every common source name in the target. -/
structure Pair (S : SharedSignature P.signature Q.signature) (u₀ : Interpretation P.theory Q.theory) where
  /-- The retained source declarations. -/
  source : DeclarationContext P
  /-- The independently retained target declarations. -/
  target : DeclarationContext Q
  /-- The target retains the written translation and its original five families of derivations. -/
  translation : IsTranslationContextPair u₀ source target
  /-- Each retained common source name has its designated target name. -/
  keeps : fixedContext S.left source ≤ fixedContext S.right target

namespace Pair

variable (U : Pair S u₀)

/-- The common signature is selected by the source, with its designated embedding in the selected target. -/
def shared : SharedSignature (signature U.source) (signature U.target) :=
  ⟨signature (fixedContext S.left U.source), fixedNames S.left U.source,
    composeNames (namesOfLE U.keeps) (fixedNames S.right U.target)⟩

/-- The original representative with its selected translation and derivation trees. -/
abbrev representative := restrictedInterpretation u₀ U.source U.target U.translation

/-- A retained fixed sort has its designated target name under the selected representative. -/
theorem fixes_sorts (compatible : S.FixesSorts u₀.onSort) : U.shared.FixesSorts U.representative.onSort :=
  fun s => Subtype.ext (compatible s.val)

/-- Genuine shared inclusions stay injective on every selected name. -/
theorem shared_isSubsignature (closed : S.IsSubsignature) : U.shared.IsSubsignature := by
  refine ⟨fixedNames_isInclusion S.left U.source closed.1, ?_⟩
  obtain ⟨hs, ht, hr, hp, hq⟩ := closed.2
  exact ⟨fun _ _ e => Subtype.ext (hs (congrArg Subtype.val e)),
    fun _ _ e => Subtype.ext (ht (congrArg Subtype.val e)), fun _ _ e => Subtype.ext (hr (congrArg Subtype.val e)),
    fun _ _ e => Subtype.ext (hp (congrArg Subtype.val e)), fun _ _ e => Subtype.ext (hq (congrArg Subtype.val e))⟩

/-- A retained source sort is fixed precisely when its original name belongs to the common vocabulary. -/
theorem fixed_iff (s : (signature U.source).SortType) :
    s ∈ Set.range U.shared.left.onSort ↔ s.val ∈ Set.range S.left.onSort := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, rfl⟩
  · rintro ⟨a, e⟩
    have kept : Declaration.sort (S.left.onSort a) ∈ U.source.declarations := by
      rw [e]
      exact s.property
    exact ⟨⟨a, kept⟩, Subtype.ext e⟩

/-- Inclusion in a larger source context preserves and reflects the fixed range. -/
theorem fixed_inclusion_iff (V : Pair S u₀) (j : U.source ≤ V.source) (s : (signature U.source).SortType) :
    (namesOfLE j).onSort s ∈ Set.range V.shared.left.onSort ↔ s ∈ Set.range U.shared.left.onSort :=
  (V.fixed_iff _).trans (U.fixed_iff _).symm

/-- The original name of a retained variable source sort. -/
def ambientVariable (s : U.shared.VariableSort) : S.VariableSort :=
  ⟨s.val.val, fun h => s.property ((U.fixed_iff _).2 h)⟩

/-- The same variable name in a larger selected source vocabulary. -/
def includeVariable (V : Pair S u₀) (j : U.source ≤ V.source) (s : U.shared.VariableSort) : V.shared.VariableSort :=
  ⟨(namesOfLE j).onSort s.val, fun h => s.property ((U.fixed_inclusion_iff V j _).1 h)⟩

end Pair

/-- A typed name map is determined by its five underlying functions. -/
private theorem names_ext {A B : Signature.{u}} {l r : SignatureNames A B}
    (hs : ∀ x, l.onSort x = r.onSort x) (ht : ∀ x, l.onTotal x = r.onTotal x)
    (hr : ∀ x, l.onRel x = r.onRel x) (hp : ∀ x, l.onPartial x = r.onPartial x)
    (hq : ∀ x, l.onQuantity x = r.onQuantity x) : l = r := by
  cases l
  cases r
  cases funext hs
  cases funext ht
  cases funext hr
  cases funext hp
  cases funext hq
  rfl

/-- A profile map through an endpoint acts on the list positions by the composite sort map. -/
private theorem profile_inputs {A B C : Type u} (a : A → B) (b : B → C) (c : A → C)
    (eqn : ∀ x, b (a x) = c x) (xs : List A) : (xs.map a).map b = xs.map c := by
  rw [List.map_map, show b ∘ a = c from funext eqn]

/-- Both result and argument positions of a composed endpoint name have the written target profile. -/
private theorem profile_arity {A B C : Type u} (a : A → B) (b : B → C) (c : A → C)
    (eqn : ∀ x, b (a x) = c x) (v : Arity A) (w : Arity C)
    (profile : SharedSignature.mapArity c v = w) :
    SharedSignature.mapArity b (SharedSignature.mapArity a v) = w :=
  (congrArg₂ Arity.mk (profile_inputs a b c eqn v.inputs) (eqn v.output)).trans profile

section Assemble

variable {A B Z : Signature.{u}} (c : SharedSignature A B) (f : A.SortType → B.SortType)
variable (l : SignatureNames A Z) (r : SignatureNames B Z)
variable (same : composeNames c.left l = composeNames c.right r)

/-- The common image of each source or target sort in the destination signature. -/
private def mergedSort : c.SortName → Z.SortType :=
  DeclarationAmalgam.desc l.onSort r.onSort (fun n => congrArg (fun e : SignatureNames c.signature Z => e.onSort n) same)

/-- The common image of source and target names together with the actual variable symbols gives a typed name map. -/
private def assemble (symbol : c.VariableSort → Z.Total)
    (symbolArity : ∀ s, (⟨[l.onSort s.val], r.onSort (f s.val)⟩ : Arity Z.SortType) = Z.totalArity (symbol s)) :
    SignatureNames (c.comparisonSignature f) Z where
  onSort := mergedSort c l r same
  onTotal := Sum.elim (DeclarationAmalgam.desc l.onTotal r.onTotal
    (fun n => congrArg (fun e : SignatureNames c.signature Z => e.onTotal n) same)) symbol
  onRel := DeclarationAmalgam.desc l.onRel r.onRel (fun n => congrArg (fun e : SignatureNames c.signature Z => e.onRel n) same)
  onPartial := DeclarationAmalgam.desc l.onPartial r.onPartial (fun n => congrArg (fun e : SignatureNames c.signature Z => e.onPartial n) same)
  onQuantity := DeclarationAmalgam.desc l.onQuantity r.onQuantity (fun n => congrArg (fun e : SignatureNames c.signature Z => e.onQuantity n) same)
  totalArity := by
    rintro (q | s)
    · induction q using Quot.inductionOn with
      | _ side =>
        cases side with
        | inl t => exact profile_arity c.leftSort (mergedSort c l r same) l.onSort (fun _ => rfl) _ _ (l.totalArity t)
        | inr t => exact profile_arity c.rightSort (mergedSort c l r same) r.onSort (fun _ => rfl) _ _ (r.totalArity t)
    · exact symbolArity s
  relInputs q := by
    induction q using Quot.inductionOn with
    | _ side =>
      cases side with
      | inl t => exact (profile_inputs c.leftSort (mergedSort c l r same) l.onSort (fun _ => rfl) _).trans (l.relInputs t)
      | inr t => exact (profile_inputs c.rightSort (mergedSort c l r same) r.onSort (fun _ => rfl) _).trans (r.relInputs t)
  partialArity q := by
    induction q using Quot.inductionOn with
    | _ side =>
      cases side with
      | inl t => exact profile_arity c.leftSort (mergedSort c l r same) l.onSort (fun _ => rfl) _ _ (l.partialArity t)
      | inr t => exact profile_arity c.rightSort (mergedSort c l r same) r.onSort (fun _ => rfl) _ _ (r.partialArity t)
  quantityArity q := by
    induction q using Quot.inductionOn with
    | _ side =>
      cases side with
      | inl t => exact profile_arity c.leftSort (mergedSort c l r same) l.onSort (fun _ => rfl) _ _ (l.quantityArity t)
      | inr t => exact profile_arity c.rightSort (mergedSort c l r same) r.onSort (fun _ => rfl) _ _ (r.quantityArity t)

end Assemble

/-- Both endpoint embeddings assign a common declaration the same comparison name in all five namespaces. -/
private theorem common_names {A B : Signature.{u}} (c : SharedSignature A B) (f : A.SortType → B.SortType) :
    composeNames c.left (c.sourceNames f) = composeNames c.right (c.targetNames f) := by
  apply names_ext
  · exact c.sharedSort
  · intro x
    exact congrArg Sum.inl (DeclarationAmalgam.shared _ _ x)
  · exact DeclarationAmalgam.shared _ _
  · exact DeclarationAmalgam.shared _ _
  · exact DeclarationAmalgam.shared _ _

namespace Pair

variable (U V : Pair S u₀)

/-- The ambient name of every retained declaration in the written comparison signature. -/
def ambient : SignatureNames (U.shared.comparisonSignature U.representative.onSort) (S.comparisonSignature u₀.onSort) :=
  assemble U.shared U.representative.onSort (composeNames (names U.source) (S.sourceNames u₀.onSort))
    (composeNames (names U.target) (S.targetNames u₀.onSort))
    (congrArg (fun t : SignatureNames S.signature (S.comparisonSignature u₀.onSort) =>
      composeNames (names (fixedContext S.left U.source)) t) (common_names S u₀.onSort))
    (fun s => Sum.inr (U.ambientVariable s)) (fun _ => rfl)

/-- Include the actual source and target primitives and their variable comparison symbols in a larger presentation. -/
def inclusion (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target) :
    SignatureNames (U.shared.comparisonSignature U.representative.onSort)
      (V.shared.comparisonSignature V.representative.onSort) :=
  let jF : fixedContext S.left U.source ≤ fixedContext S.left V.source := fun _ h => j₀ h
  assemble U.shared U.representative.onSort
    (composeNames (namesOfLE j₀) (V.shared.sourceNames V.representative.onSort))
    (composeNames (namesOfLE j₁) (V.shared.targetNames V.representative.onSort))
    (congrArg (composeNames (namesOfLE jF)) (common_names V.shared V.representative.onSort))
    (fun s => Sum.inr (U.includeVariable V j₀ s)) (fun _ => rfl)

/-- Embedding the five source name families commutes with erasure into the ambient comparison signature. -/
theorem ambient_source :
    composeNames (U.shared.sourceNames U.representative.onSort) U.ambient =
      composeNames (names U.source) (S.sourceNames u₀.onSort) := rfl

/-- Embedding the five target name families commutes with erasure into the ambient comparison signature. -/
theorem ambient_target :
    composeNames (U.shared.targetNames U.representative.onSort) U.ambient =
      composeNames (names U.target) (S.targetNames u₀.onSort) := rfl

/-- Erasing a retained variable symbol gives exactly its original comparison symbol. -/
theorem ambient_symbol (s : U.shared.VariableSort) :
    U.ambient.onTotal (comparisonSymbol U.shared U.representative.onSort s) =
      comparisonSymbol S u₀.onSort (U.ambientVariable s) := rfl

/-- The source inclusion commutes with all five source name maps. -/
theorem inclusion_source (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target) :
    composeNames (U.shared.sourceNames U.representative.onSort) (U.inclusion V j₀ j₁) =
      composeNames (namesOfLE j₀) (V.shared.sourceNames V.representative.onSort) := rfl

/-- The target inclusion commutes with all five target name maps. -/
theorem inclusion_target (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target) :
    composeNames (U.shared.targetNames U.representative.onSort) (U.inclusion V j₀ j₁) =
      composeNames (namesOfLE j₁) (V.shared.targetNames V.representative.onSort) := rfl

/-- The included variable symbol belongs to the same source sort in the larger comparison signature. -/
theorem inclusion_symbol (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target) (s : U.shared.VariableSort) :
    (U.inclusion V j₀ j₁).onTotal (comparisonSymbol U.shared U.representative.onSort s) =
      comparisonSymbol V.shared V.representative.onSort (U.includeVariable V j₀ s) := rfl

end Pair

/-- Two functions on an amalgam agree when their values on both endpoint inclusions agree. -/
private theorem on_amalgam {F A B C : Type u} {l : F → A} {r : F → B}
    (g h : DeclarationAmalgam l r → C)
    (left : ∀ a, g (DeclarationAmalgam.left l r a) = h (DeclarationAmalgam.left l r a))
    (right : ∀ b, g (DeclarationAmalgam.right l r b) = h (DeclarationAmalgam.right l r b)) :
    ∀ q, g q = h q := by
  intro q
  induction q using Quot.inductionOn with
  | _ t =>
    cases t with
    | inl a => exact left a
    | inr b => exact right b

/-- The two endpoint maps and the variable symbols determine the map of the entire comparison signature. -/
theorem ext {A B Z : Signature.{u}} (c : SharedSignature A B) (f : A.SortType → B.SortType)
    {m n : SignatureNames (c.comparisonSignature f) Z}
    (left : composeNames (c.sourceNames f) m = composeNames (c.sourceNames f) n)
    (right : composeNames (c.targetNames f) m = composeNames (c.targetNames f) n)
    (symbols : ∀ s, m.onTotal (comparisonSymbol c f s) = n.onTotal (comparisonSymbol c f s)) : m = n := by
  apply names_ext
  · exact on_amalgam m.onSort n.onSort
      (fun a => congrArg (fun e : SignatureNames A Z => e.onSort a) left)
      (fun b => congrArg (fun e : SignatureNames B Z => e.onSort b) right)
  · rintro (q | s)
    · exact on_amalgam (fun q => m.onTotal (.inl q)) (fun q => n.onTotal (.inl q))
        (fun a => congrArg (fun e : SignatureNames A Z => e.onTotal a) left)
        (fun b => congrArg (fun e : SignatureNames B Z => e.onTotal b) right) q
    · exact symbols s
  · exact on_amalgam m.onRel n.onRel
      (fun a => congrArg (fun e : SignatureNames A Z => e.onRel a) left)
      (fun b => congrArg (fun e : SignatureNames B Z => e.onRel b) right)
  · exact on_amalgam m.onPartial n.onPartial
      (fun a => congrArg (fun e : SignatureNames A Z => e.onPartial a) left)
      (fun b => congrArg (fun e : SignatureNames B Z => e.onPartial b) right)
  · exact on_amalgam m.onQuantity n.onQuantity
      (fun a => congrArg (fun e : SignatureNames A Z => e.onQuantity a) left)
      (fun b => congrArg (fun e : SignatureNames B Z => e.onQuantity b) right)

namespace Pair

variable (U V W : Pair S u₀)

/-- Identity context inclusion fixes all endpoint and variable names. -/
theorem inclusion_id :
    U.inclusion U (le_refl _) (le_refl _) = SignatureNames.identity (U.shared.comparisonSignature U.representative.onSort) :=
  ComparisonContext.ext U.shared U.representative.onSort rfl rfl (fun _ => rfl)

/-- Successive inclusions send all comparison names to the names of the composite inclusion. -/
theorem inclusion_comp (i₀ : U.source ≤ V.source) (i₁ : U.target ≤ V.target)
    (j₀ : V.source ≤ W.source) (j₁ : V.target ≤ W.target) :
    composeNames (U.inclusion V i₀ i₁) (V.inclusion W j₀ j₁) =
      U.inclusion W (i₀.trans j₀) (i₁.trans j₁) :=
  ComparisonContext.ext U.shared U.representative.onSort rfl rfl (fun _ => rfl)

/-- Erasing the larger presentation after inclusion gives the original name at every retained generator. -/
theorem inclusion_ambient (i₀ : U.source ≤ V.source) (i₁ : U.target ≤ V.target) :
    composeNames (U.inclusion V i₀ i₁) V.ambient = U.ambient :=
  ComparisonContext.ext U.shared U.representative.onSort rfl rfl (fun _ => rfl)

end Pair
end SHIGURE.SemanticChanges.ComparisonContext
end
