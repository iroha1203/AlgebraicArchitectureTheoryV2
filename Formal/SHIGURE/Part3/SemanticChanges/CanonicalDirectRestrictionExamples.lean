import Formal.SHIGURE.Part3.SemanticChanges.CanonicalPrimitiveDirectRestriction
import Formal.SHIGURE.Part3.SemanticChanges.NativeCanonicalPrimitiveComparisons
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonSquareExamples

/-!
# Two proper restrictions of a native comparison

The initial segments of the three declared sorts give the chain of contexts
retaining one, two and three sorts. A symbol at the first sort flips a Boolean,
while the symbol at the second sort is the identity. Each restriction acts on
the actual named native models and their preserving maps. The fixed signature
is empty, so both endpoint reference isomorphisms are unique.
-/

open CategoryTheory

noncomputable section

namespace SHIGURE.SemanticChanges.CanonicalDirectRestrictionExamples

open DeclarationContext.Selected PrimitiveDirectRestriction CanonicalPrimitiveDirectRestriction
open NativeCartesian

/-- A signature whose only declarations are the elements of its sort type. -/
private def alphabet (S : Type) : Signature where
  SortType := S
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity x := nomatch x
  relInputs x := nomatch x
  partialArity x := nomatch x
  quantityArity x := nomatch x

/-- The empty common vocabulary embeds into the declared sorts. -/
private def emptyNames : SignatureNames (alphabet Empty) (alphabet (Fin 3)) where
  onSort x := nomatch x
  onTotal x := nomatch x
  onRel x := nomatch x
  onPartial x := nomatch x
  onQuantity x := nomatch x
  totalArity x := nomatch x
  relInputs x := nomatch x
  partialArity x := nomatch x
  quantityArity x := nomatch x

/-- The three sorts are all variable. -/
def common : SharedSignature (alphabet (Fin 3)) (alphabet (Fin 3)) :=
  ⟨alphabet Empty, emptyNames, emptyNames⟩

/-- These are genuine duplicate-free name inclusions at both endpoints. -/
theorem closed : common.IsSubsignature := by
  have e : emptyNames.IsInclusion := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro x <;> exact nomatch x
  exact ⟨e, e⟩

/-- No Law is required by the presentation on the three sorts. -/
abbrev language := ComparisonContext.fixedPresentation (alphabet (Fin 3))

/-- The context selects exactly the declarations with sort index below the cutoff. -/
def scope (n : ℕ) : DeclarationContext language where
  declarations
    | .sort s => s.val < n
    | _ => False
  closed := by
    intro d _
    cases d with
    | sort s => exact Set.empty_subset _
    | total f => exact nomatch f
    | relation r => exact nomatch r
    | partialOp p => exact nomatch p
    | quantity q => exact nomatch q
    | law l => exact nomatch l

/-- Inclusion between initial segments is a declaration-context inclusion. -/
theorem inside {m n : ℕ} (e : m ≤ n) : scope m ≤ scope n := by
  intro d h
  cases d with
  | sort s => exact Nat.lt_of_lt_of_le h e
  | total f => exact nomatch f
  | relation r => exact nomatch r
  | partialOp p => exact nomatch p
  | quantity q => exact nomatch q
  | law l => exact nomatch l

/-- Sorts one and two witness that the two successive inclusions are proper. -/
theorem proper_contexts : scope 1 < scope 2 ∧ scope 2 < scope 3 := by
  refine ⟨lt_of_le_not_ge (inside (by decide)) ?_, lt_of_le_not_ge (inside (by decide)) ?_⟩
  · intro h
    exact (by decide : ¬ (1 < 1)) (h (show Declaration.sort (1 : Fin 3) ∈ (scope 2).declarations from (by decide : 1 < 2)))
  · intro h
    exact (by decide : ¬ (2 < 2)) (h (show Declaration.sort (2 : Fin 3) ∈ (scope 3).declarations from (by decide : 2 < 3)))

/-- The selected identity interpretation keeps the original sort and every one
of its translation trees in each context. -/
def pair (n : ℕ) : ComparisonContext.Pair (P := language) (Q := language)
    common (Interpretation.identity language.theory) where
  source := scope n
  target := scope n
  translation := by
    refine ⟨fun _ h => h, ?_, ?_, ?_, ?_, ?_⟩
    · intro f
      exact nomatch f
    · intro r
      exact nomatch r
    · intro p
      exact nomatch p
    · intro q
      exact nomatch q
    · intro l
      exact nomatch l.val
  keeps := le_refl _

/-- The genuinely selected fixed theory has no primitive to translate. -/
private def fixedWitness (n : ℕ) :
    FixedTranslationWitness (P := presentation (scope n)) (Q := presentation (scope n))
      (pair n).shared (pair n).representative where
  sorts s := nomatch s.val
  operation op := by
    cases op with
    | total x => exact nomatch x.val
    | partialOp x => exact nomatch x.val
    | quantity x => exact nomatch x.val
  relation r := nomatch r.val
  domain p := nomatch p.val

/-- The canonical native program semantics and reducts at the selected names. -/
private abbrev dataAt (n : ℕ) :=
  interpretationData (P := presentation (scope n)) (Q := presentation (scope n))
    (sh := (pair n).shared) (i := (pair n).representative)
    ((pair n).shared_isSubsignature closed) (fixedWitness n)

/-- The actual model category over the selected fixed vocabulary. -/
private abbrev Fixed (n : ℕ) := (rule (signatureTheory (pair n).shared.signature)).Category

/-- There is exactly one map between native models of the empty signature. -/
private def emptyMap {n : ℕ} (A B : Fixed n) : A ⟶ B :=
  ⟨(fun s => nomatch s.val), {
    total := fun x => nomatch x.val
    relation := fun x => nomatch x.val
    partialOp := fun x => nomatch x.val
    quantity := fun x => nomatch x.val }⟩

/-- Empty-reference model maps are determined on the empty family of sorts. -/
private theorem empty_ext {n : ℕ} {A B : Fixed n} (f g : A ⟶ B) : f = g :=
  Subtype.ext (funext fun s => nomatch s.val)

/-- The unique comparison between two actual empty reducts. -/
def emptyIso {n : ℕ} (A B : Fixed n) : A ≅ B :=
  ⟨emptyMap A B, emptyMap B A, empty_ext _ _, empty_ext _ _⟩

/-- A native model with the specified carriers at all retained sorts. -/
private def model (n : ℕ) (X : SortName (scope n) → Type) : (rule (theory (scope n))).Category :=
  ⟨{ carrier := X
     total := fun f => nomatch f.val
     relation := fun r => nomatch r.val
     partialDomain := fun p => nomatch p.val
     partialValue := fun p => nomatch p.val
     quantity := fun q => nomatch q.val }, fun l => nomatch l.val.val⟩

/-- Choose the common reference by restricting a Boolean model to its empty reduct. -/
abbrev reference (n : ℕ) : Fixed n :=
  (signatureRealization (theory (scope n)) (pair n).shared.left).reduct.obj (model n fun _ => Bool)

/-- The native reduct at either specified endpoint embedding. -/
private abbrev red (n : ℕ) (k : SignatureNames (pair n).shared.signature (signature (scope n))) :=
  (signatureRealization (theory (scope n)) k).reduct

/-- The displayed source and target endpoints use their actual specified embeddings. -/
private abbrev Endpt (n : ℕ) (k : SignatureNames (pair n).shared.signature (signature (scope n))) :=
  ReferencedPrimitiveModel (red n k) (reference n)

/-- Admit the Boolean model at each of the two endpoint embeddings. -/
def point (n : ℕ) (k : SignatureNames (pair n).shared.signature (signature (scope n))) : Endpt n k :=
  ⟨model n (fun _ => Bool), emptyIso _ _⟩

/-- In this signature any family of actual set maps preserves the retained
primitives and the identification with the common reference. -/
def mapOf {n : ℕ} {k : SignatureNames (pair n).shared.signature (signature (scope n))}
    {A B : Endpt n k} (f : ∀ s, (rule (theory (scope n))).carrier A.endpoint s ⟶
      (rule (theory (scope n))).carrier B.endpoint s) : A ⟶ B :=
  ⟨⟨f, {
      total := fun x => nomatch x.val
      relation := fun x => nomatch x.val
      partialOp := fun x => nomatch x.val
      quantity := fun x => nomatch x.val }⟩, empty_ext (n := n) _ _⟩

/-- A named reduct on every endpoint object and on each of its actual maps. -/
abbrev inclusion {m n : ℕ} (e : m ≤ n) :=
  namedRealization (K := theory (scope m)) (T := theory (scope n)) (namesOfLE (inside e))
    (fun l => nomatch l.val.val)

/-- Actual inclusion of the retained fixed names. -/
private abbrev fixedInclusion {m n : ℕ} (e : m ≤ n) : Fixed n ⥤ Fixed m :=
  (signatureRealization (signatureTheory (pair n).shared.signature)
    (namesOfLE (U := ComparisonContext.fixedContext common.left (scope m))
      (V := ComparisonContext.fixedContext common.left (scope n)) (by
        intro d h
        change ComparisonContext.fixedName (P := language) common.left d ∈ (scope m).declarations at h
        change ComparisonContext.fixedName (P := language) common.left d ∈ (scope n).declarations
        exact inside e h))).reduct

/-- The square of named reducts commutes on all maps to the empty reference. -/
def fixedSquare {m n : ℕ} (e : m ≤ n)
    (k : SignatureNames (pair n).shared.signature (signature (scope n)))
    (l : SignatureNames (pair m).shared.signature (signature (scope m))) :
    (inclusion e).reduct ⋙ red m l ≅ red n k ⋙ fixedInclusion e :=
  NatIso.ofComponents (fun _ => emptyIso _ _) (fun _ => empty_ext _ _)

/-- The literal restriction of referenced native endpoint models. -/
private abbrev res {m n : ℕ} (e : m ≤ n)
    (k : SignatureNames (pair n).shared.signature (signature (scope n)))
    (l : SignatureNames (pair m).shared.signature (signature (scope m))) :=
  referencedRestriction (inclusion e).reduct (fixedInclusion e)
    (emptyIso ((fixedInclusion e).obj (reference n)) (reference m)) (fixedSquare e k l)

/-- The retained carrier computation, obtained from the named primitive reduct. -/
private abbrev retained {m n : ℕ} (e : m ≤ n)
    (k : SignatureNames (pair n).shared.signature (signature (scope n)))
    (l : SignatureNames (pair m).shared.signature (signature (scope m))) :=
  namedRetains (M := reference n) (M' := reference m) (inclusion e) (fixedInclusion e)
    (emptyIso _ _) (fixedSquare e k l)

/-- The referenced theory pull acts on the actual large-context models. -/
private abbrev pull (n : ℕ) :=
  ReferencedPrimitiveModel.lift (pullback (pair n).representative) (dataAt n).reference.comparison (reference n)

/-- The two orders of declaration restriction and theory pull have identical
carriers because the selected interpretation is the identity on the original names. -/
private def chi {m n : ℕ} (e : m ≤ n) :
    pull n ⋙ res e (pair n).shared.left (pair m).shared.left ≅
      res e (pair n).shared.right (pair m).shared.right ⋙ pull m :=
  NatIso.ofComponents (fun _ => {
    hom := mapOf (fun _ => 𝟙 _)
    inv := mapOf (fun _ => 𝟙 _)
    hom_inv_id := rfl
    inv_hom_id := rfl }) (fun _ => rfl)

/-- The named target restriction includes the translated sort square. -/
private abbrev targetRetains {m n : ℕ} (e : m ≤ n) :=
  (retained e (pair n).shared.right (pair m).shared.right).translated
    (e := (namesOfLE (inside e)).onSort) (pair n).representative.onSort (pair m).representative.onSort
    (fun _ => rfl)

/-- Model-level interchange is identity on each retained sort for every model. -/
private theorem compatible {m n : ℕ} (e : m ≤ n) :
    Compatible (retained e (pair n).shared.left (pair m).shared.left) (targetRetains e)
      (referencedCoordinates (S := theory (scope n)) (T := theory (scope n))
      (sh := (pair n).shared) (i := (pair n).representative) (dataAt n) (reference n)) (referencedCoordinates (S := theory (scope m)) (T := theory (scope m))
      (sh := (pair m).shared) (i := (pair m).representative) (dataAt m) (reference m))
      (chi e) := fun _ => rfl

/-- The actual families of written symbols satisfying the selected six equations. -/
private abbrev Symbols (n : ℕ) (A : Endpt n (pair n).shared.left) (B : Endpt n (pair n).shared.right) :=
  {H : ∀ s : (pair n).shared.VariableSort,
      (rule (theory (scope n))).carrier A.endpoint s.val ⟶
      (rule (theory (scope n))).carrier B.endpoint ((pair n).representative.onSort s.val) //
    (dataAt n).reference.SixEquations (M := reference n) (dataAt n).target A B H}

/-- The first original name is assigned negation and the other two the identity. -/
private def booleanValue (s : Fin 3) : Bool → Bool :=
  if s = 0 then Bool.not else id

/-- Each value is independently written; the selected language has no primitive constraints. -/
def initial (n : ℕ) : Symbols n (point n (pair n).shared.left) (point n (pair n).shared.right) :=
  ⟨fun s => ↾(booleanValue s.val.val),
    ⟨{ total := fun x => nomatch x.val
       relation := fun x => nomatch x.val
       domain := fun x => nomatch x.val
       partialValue := fun x => nomatch x.val
       quantity := fun x => nomatch x.val }, fun x => nomatch x.val⟩⟩

/-- Apply the canonical six-equation restriction to an arbitrary written
assignment in these native models. -/
private def restrictSymbols {m n : ℕ} (e : m ≤ n)
    {A : Endpt n (pair n).shared.left} {B : Endpt n (pair n).shared.right} (H : Symbols n A B) :
    Symbols m ((res e (pair n).shared.left (pair m).shared.left).obj A)
      ((res e (pair n).shared.right (pair m).shared.right).obj B) :=
  restrictToSix (S := theory (scope m)) (T := theory (scope m))
      (sh := (pair m).shared) (i := (pair m).representative) (dataAt m) (referencedCoordinates (S := theory (scope n)) (T := theory (scope n))
      (sh := (pair n).shared) (i := (pair n).representative) (dataAt n) (reference n))
    (retained e (pair n).shared.left (pair m).shared.left) (targetRetains e) (chi e) (compatible e)
    (sixImageEquiv (S := theory (scope n)) (T := theory (scope n))
      (sh := (pair n).shared) (i := (pair n).representative) (dataAt n) A B H)

/-- At each stage the included declaration and its directly restricted
value are the original larger-context variable name and its map. -/
private theorem restrict_symbol {m n : ℕ} (e : m ≤ n)
    {A : Endpt n (pair n).shared.left} {B : Endpt n (pair n).shared.right}
    (H : Symbols n A B) (s : (pair m).shared.VariableSort) :
    ((pair m).inclusion (pair n) (inside e) (inside e)).onTotal
        (comparisonSymbol (pair m).shared (pair m).representative.onSort s) =
      comparisonSymbol (pair n).shared (pair n).representative.onSort
        ((pair m).includeVariable (pair n) (inside e) s) ∧
    (restrictSymbols e H).val s = H.val ((pair m).includeVariable (pair n) (inside e) s) := by
  have names := supported_variable (pair m) (pair n) (dataAt n).reference (inside e) (inside e)
    (M := reference n) A B H.val s
  exact ⟨names.1, names.2⟩

/-- A selected sort below the cutoff gives an actual comparison variable. -/
def slot {n : ℕ} (s : Fin 3) (keep : s.val < n) : (pair n).shared.VariableSort :=
  ⟨⟨s, keep⟩, fun ⟨a, _⟩ => nomatch a.val⟩

/-- The first retained symbol flips the Boolean after both restrictions.
The other symbol surviving the first restriction fixes the same Boolean. -/
theorem two_stage_values :
    let H := restrictSymbols (by decide : 2 ≤ 3) (initial 3)
    let K := restrictSymbols (by decide : 1 ≤ 2) H
    K.val (slot 0 (by decide)) false = true ∧ H.val (slot 1 (by decide)) false = false := by
  dsimp only
  rw [(restrict_symbol (by decide : 1 ≤ 2) _ _).2,
    (restrict_symbol (by decide : 2 ≤ 3) _ _).2, (restrict_symbol (by decide : 2 ≤ 3) _ _).2]
  exact ⟨rfl, rfl⟩

/-- Flip both endpoint models by a genuine structure isomorphism. -/
private def flip (n : ℕ) (k : SignatureNames (pair n).shared.signature (signature (scope n))) :
    point n k ≅ point n k where
  hom := mapOf (fun _ => ↾Bool.not)
  inv := mapOf (fun _ => ↾Bool.not)
  hom_inv_id := Subtype.ext (Subtype.ext (funext fun _ =>
    ConcreteCategory.hom_ext (C := Type) _ _ (fun x => by cases x <;> rfl)))
  inv_hom_id := Subtype.ext (Subtype.ext (funext fun _ =>
    ConcreteCategory.hom_ext (C := Type) _ _ (fun x => by cases x <;> rfl)))

/-- The full raw comparison reads the same independent values as the large assignment. -/
private def raw (n : ℕ) : Comma
    (ReferencedPrimitiveModel.forget (red n (pair n).shared.left) (reference n) ⋙
      ruleCarriers (rule (theory (scope n))))
    ((ReferencedPrimitiveModel.forget (red n (pair n).shared.right) (reference n) ⋙
      ruleCarriers (rule (theory (scope n)))) ⋙ select (Type) (pair n).representative.onSort) :=
  ⟨point n (pair n).shared.left, point n (pair n).shared.right,
    fun s => ↾(booleanValue s.val)⟩

/-- The raw object used by the endpoint comparison is the carrier image of
the actual six-equation assignment, on every declared sort. -/
theorem raw_written (n : ℕ) (s : SortName (scope n)) :
    (raw n).hom s = ((sixImageEquiv (S := theory (scope n)) (T := theory (scope n))
      (sh := (pair n).shared) (i := (pair n).representative) (dataAt n) (point n (pair n).shared.left)
      (point n (pair n).shared.right)) (initial n)).val s := by
  rw [sixImageEquiv_component]
  exact ((dataAt n).reference.components_variable _ _ (initial n).val
    (slot s.val s.property)).symm

/-- The Boolean flip at each endpoint commutes with the large assignment. -/
private def comparison (n : ℕ) : (⟨raw n⟩ : Core _) ⟶ ⟨raw n⟩ :=
  ⟨Comma.isoMk (flip n (pair n).shared.left) (flip n (pair n).shared.right) (by
    funext s
    apply ConcreteCategory.hom_ext (C := Type)
    intro x
    change booleanValue s.val (!x) = !(booleanValue s.val x)
    unfold booleanValue
    split <;> rfl)⟩

/-- On the doubly restricted comparison both actual endpoint isomorphisms
still send false to true at the retained sort. -/
theorem two_stage_comparison :
    let L := restrictRaw (retained (by decide : 2 ≤ 3) (pair 3).shared.left (pair 2).shared.left)
      (targetRetains (by decide : 2 ≤ 3))
    let K := restrictRaw (retained (by decide : 1 ≤ 2) (pair 2).shared.left (pair 1).shared.left)
      (targetRetains (by decide : 1 ≤ 2))
    let a := K.core.map (L.core.map (comparison 3))
    a.iso.hom.left.val.val (slot 0 (by decide : 0 < 1)).val false = true ∧
      a.iso.hom.right.val.val (slot 0 (by decide : 0 < 1)).val false = true := ⟨rfl, rfl⟩

/-- Conjugation in the three-state model fails the actual retained-map law,
despite giving a genuine equivalence and preserving its object carriers. -/
theorem conjugation_rejects_retention :
    ∃ (S : Signature) (r : StructureRule.{0,0,1,0,0,1} S (Cat.of Type) Unit)
      (L : r.Category ⥤ r.Category), L.IsEquivalence ∧
        PullbackCarrierIdentification r r L id ∧ ¬ Retains (ruleCarriers r) (ruleCarriers r) L id := by
  have package {S : Signature} {r : StructureRule.{0,0,1,0,0,1} S (Cat.of Type) Unit}
      {L : r.Category ⥤ r.Category} {c : PullbackCarrierIdentification r r L id}
      (reject : ¬ PrimitiveComparisonSquares.PullbackCarrierMapLaw r r L id c) (equiv : L.IsEquivalence) :
      L.IsEquivalence ∧ PullbackCarrierIdentification r r L id ∧
        ¬ Retains (ruleCarriers r) (ruleCarriers r) L id :=
    ⟨equiv, c, fun h => reject (fun f s => h.map_carrier f s)⟩
  exact ⟨_, _, _, package PrimitiveComparisonSquareExamples.conjugation_rejects_pull_map
    (PrimitiveComparisonSquareExamples.conjugatePull_isEquivalence _)⟩

end SHIGURE.SemanticChanges.CanonicalDirectRestrictionExamples
