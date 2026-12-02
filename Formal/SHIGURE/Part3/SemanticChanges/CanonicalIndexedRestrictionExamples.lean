import Formal.SHIGURE.Part3.SemanticChanges.CanonicalDirectRestrictionExamples
import Formal.SHIGURE.Part3.SemanticChanges.CanonicalPrimitiveIndexedRestriction
import Formal.SHIGURE.Part3.SemanticChanges.NativeCoherentTheoryMode

/-!
# Direct indexed restriction on the three native declaration contexts

The one-, two-, and three-sort contexts of the fixed-interpretation example
are placed at both vertices of a walking theory arrow. Its representative is
the actual restriction of the ambient identity interpretation. Both endpoint
functors on each context inclusion are native named reducts. Their action on
the two-stage comparison presentation can be read at every retained variable.
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace SHIGURE.SemanticChanges.CanonicalIndexedRestrictionExamples

open DeclarationContext.Selected NativeCartesian CanonicalPrimitiveIndexedRestriction
open PrimitiveIndexedDirectRestriction

open CanonicalDirectRestrictionExamples (common closed language scope inside pair reference point mapOf
  inclusion fixedSquare emptyIso slot initial proper_contexts)

/-- Agreement of the actual representatives on this sort-only vocabulary. -/
private def witness (n : ℕ)
    (l r : Interpretation (theory (scope n)) (theory (scope n))) (sorts : l.onSort = r.onSort) :
    InterpretationWitness (P := presentation (scope n)) (Q := presentation (scope n)) l r where
  sortEq := sorts
  operation op := by cases op <;> rename_i n <;> exact nomatch n.val
  relation n := nomatch n.val
  domain n := nomatch n.val

/-- Each theory index carries the selected presentation; every interpretation
uses the actual restricted translation and its original preservation trees. -/
private def presentations (n : ℕ) : TheoryPresentationData (Fin 2) where
  presentation _ := presentation (scope n)
  representative _ := (pair n).representative
  fixedSignature := (pair n).shared.signature
  fixedNames _ := ⟨(pair n).shared.left, ((pair n).shared_isSubsignature closed).1⟩
  fixedSorts _ s := nomatch s.val
  identityWitness _ := witness n _ _ rfl
  compositionWitness _ _ := witness n _ _ rfl

/-- There are no additional fixed primitive derivations on the selected empty reduct. -/
private def permitted (n : ℕ) : (presentations n).DerivedFixedRepresentatives :=
  fun _ => {
    sorts := fun s => nomatch s.val
    operation := fun op => by cases op <;> rename_i n <;> exact nomatch n.val
    relation := fun n => nomatch n.val
    domain := fun n => nomatch n.val }

/-- The ambient-indexed data of all native models of this context. -/
private abbrev models (n : ℕ) :=
  ModelsAt.ofTheoryModels (nativeTheoryModels (presentations n) (reference n))

/-- The semantic category is the whole referenced native category itself. -/
private abbrev fiber (n : ℕ) := (models n).pack.Models 0

/-- Keep these true semantic categories constant over the walking theory index. -/
private abbrev semantics (n : ℕ) : TheorySemantics (Fin 2) :=
  ((Functor.const (Fin 2)ᵒᵖ).obj (Cat.of (fiber n))).toPseudoFunctor'

/-- Display each fiber by identity. The arrow chart compares with the
actual referenced native pullback by the identity map on every named sort. -/
private def action (n : ℕ) : (models n).pack.Action (semantics n) :=
  theoryAction (presentations n) (reference n) (permitted n) (semantics n)
    (fun _ => CategoryTheory.Equivalence.refl) (fun _ => NatIso.ofComponents (fun _ => {
      hom := mapOf (n := n) (k := (pair n).shared.left) fun _ => 𝟙 _
      inv := mapOf (n := n) (k := (pair n).shared.left) fun _ => 𝟙 _
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl))

/-- The inverse images of the two declaration sets give the actual
inclusion of the fixed contexts. -/
private theorem fixedInside {m n : ℕ} (e : m ≤ n) :
    ComparisonContext.fixedContext common.left (scope m) ≤ ComparisonContext.fixedContext common.left (scope n) := by
  intro d kept
  change ComparisonContext.fixedName (P := language) common.left d ∈ (scope m).declarations at kept
  change ComparisonContext.fixedName (P := language) common.left d ∈ (scope n).declarations
  exact inside e kept

/-- An actual context inclusion induces injective maps on all five name spaces. -/
private def subsig {P : PrimitivePresentation} {U V : DeclarationContext P} (h : U ≤ V) :
    Subsignature (signature U) (signature V) := by
  refine ⟨namesOfLE h, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x y e
  · exact Subtype.ext (congrArg (fun z : SortName V => z.val) e)
  · exact Subtype.ext (congrArg (fun z : Total V => z.val) e)
  · exact Subtype.ext (congrArg (fun z : Rel V => z.val) e)
  · exact Subtype.ext (congrArg (fun z : Partial V => z.val) e)
  · exact Subtype.ext (congrArg (fun z : Quantity V => z.val) e)

/-- Construct the named model restriction at the genuine signature inclusions,
including its action on the entire fixed primitive structure. -/
private def named {m n : ℕ} (e : m ≤ n) : NamedRestriction (models n) (models m) where
  fixed := subsig (fixedInside e)
  fixedInputs := (inputs (signatureTheory (presentations m).fixedSignature)
    (signatureTheory (presentations n).fixedSignature) (namesOfLE (fixedInside e)).onSort).toSupported
  fixedReduct := signatureRealization (signatureTheory (presentations n).fixedSignature) (namesOfLE (fixedInside e))
  reference := emptyIso (n := m) _ _
  names _ := subsig (inside e)
  fixed_range _ s := (pair m).fixed_inclusion_iff (pair n) (inside e) s
  sort_comm _ _ := rfl
  input _ := (inputs (theory (scope m)) (theory (scope n)) (namesOfLE (inside e)).onSort).toSupported
  endpoint _ := inclusion e
  shared _ := fixedSquare e (pair n).shared.left (pair m).shared.left

/-- The strong transformation uses the very same named reduct on every fiber. -/
private def change {m n : ℕ} (e : m ≤ n) : semantics n ⟶ semantics m where
  app _ := ((named e).models 0).toCatHom
  naturality _ := Cat.Hom.isoMk (Iso.refl _)
  naturality_naturality θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    have h : θ = 𝟙 _ := Subsingleton.elim _ _
    subst θ
    simp
  naturality_id _ := by apply Cat.Hom₂.ext; apply NatTrans.ext; funext A; rfl
  naturality_comp _ _ := by apply Cat.Hom₂.ext; apply NatTrans.ext; funext A; rfl

/-- Both readings of a semantic restriction use the same named reduct. -/
private def display {m n : ℕ} (e : m ≤ n) :
    (named e).Displays (action n) (action m) (change e) :=
  fun _ => Iso.refl _

/-- All model-level restriction and theory-pullback comparisons are identity
on retained carriers before any assignment of comparison symbols. -/
private theorem compatible {m n : ℕ} (e : m ≤ n) :
    NamedRestriction.CompatibleCharts (display e) := by
  intro i k f A
  rfl

/-- A written variable in the upper direct presentation is evaluated by
selecting its original named component at either theory index. -/
private theorem kept {m n : ℕ} (e : m ≤ n) {i k : Fin 2}
    (f : i ⟶ k) (A : theoryFiber (semantics n) i) (B : theoryFiber (semantics n) k)
    (H : (action n).Symbols f A B) (s : ((presentations m).sharedNames i k).VariableSort) :
    (NamedRestriction.symbols (display e) (compatible e) f A B H).val s =
      H.val ((named e).variableName s) :=
  NamedRestriction.symbols_variable (display e) (compatible e) f A B H s

/-- The nonidentity theory change from index zero to index one. -/
private abbrev edge : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- The whole native indexed presentation uses the same original written
Boolean assignment as the fixed-interpretation example. -/
private abbrev written : (action 3).Symbols edge
    (point 3 (pair 3).shared.left) (point 3 (pair 3).shared.left) :=
  ⟨(initial 3).val, ⟨{
    total := fun n => nomatch n.val
    relation := fun n => nomatch n.val
    domain := fun n => nomatch n.val
    partialValue := fun n => nomatch n.val
    quantity := fun n => nomatch n.val }, fun n => nomatch n.val⟩⟩

/-- Along the nonidentity theory change, negation survives both proper
inclusions, and the second symbol survives the first inclusion as the identity. -/
theorem two_stage_values :
    scope 1 < scope 2 ∧ scope 2 < scope 3 ∧
    (let j := (by decide : 2 ≤ 3)
     let h := (by decide : 1 ≤ 2)
     let H := NamedRestriction.symbols (display j) (compatible j) edge _ _ written
     let K := NamedRestriction.symbols (display h) (compatible h) edge _ _ H
     K.val (slot (n := 1) 0 (by decide)) false = true ∧ H.val (slot (n := 2) 1 (by decide)) false = false) := by
  refine ⟨proper_contexts.1, proper_contexts.2, ?_⟩
  dsimp only
  rw [kept, kept, kept]
  exact ⟨rfl, rfl⟩

/-- The two directly computed restrictions agree with the two genuine
semantic transports on all indexed comparison morphisms. Here comparison
morphisms retain both theory indices, since every isomorphism in `Fin 2`
is an identity. -/
theorem two_stage_comparison_functors :
    let j := (by decide : 2 ≤ 3)
    let h := (by decide : 1 ≤ 2)
    NamedRestriction.functor (display j) (compatible j) ⋙ NamedRestriction.functor (display h) (compatible h) =
      (action 3).primitiveMode.transport (action 2).primitiveMode (change j) ⋙
      (action 2).primitiveMode.transport (action 1).primitiveMode (change h) := by
  dsimp only
  rw [NamedRestriction.functor_eq, NamedRestriction.functor_eq]

end SHIGURE.SemanticChanges.CanonicalIndexedRestrictionExamples
