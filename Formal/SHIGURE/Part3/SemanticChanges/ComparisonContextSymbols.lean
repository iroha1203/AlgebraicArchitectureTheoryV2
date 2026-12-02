import Formal.SHIGURE.Part3.SemanticChanges.ComparisonContextNames
import Formal.SHIGURE.Part3.SemanticChanges.ComparisonNameSubstitution

/-!
# Restriction of the written comparison substitutions

Each retained position keeps the identity term for a shared sort or the
application of its actual unary comparison symbol for a variable sort.
-/

open SHIGURE.DeclarationContext.Selected

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.ComparisonContext

/-- Naming or transporting a position preserves its index when two free contexts are equal. -/
private theorem mapPosition₂ {A B C : Type u} {Γ : List A} {a : A} (f : A → B) (g : B → C)
    (i : Var Γ a) : HEq ((i.mapSorts f).mapSorts g) (i.mapSorts (g ∘ f)) :=
  (cast_heq (congrArg (fun G => Var G (g (f a)))
    (List.map_map (f := f) (g := g) (l := Γ))) _).symm.trans
    (heq_of_eq (Renaming.castContext_mapSorts_twice f g i))

/-- Changing the context of a position before mapping its sort preserves the resulting position. -/
private theorem congrPositionMap {A B : Type u} {Γ Δ : List A} {a : A}
    (h : Γ = Δ) (f : A → B) {i : Var Γ a} {j : Var Δ a} (hij : HEq i j) :
    HEq (i.mapSorts f) (j.mapSorts f) := by
  cases h
  cases eq_of_heq hij
  rfl

/-- Three successive sort maps send a position to its image under their composite. -/
private theorem mapPosition₃ {A B C D : Type u} {Γ : List A} {a : A}
    (f : A → B) (g : B → C) (k : C → D) (i : Var Γ a) :
    HEq (((i.mapSorts f).mapSorts g).mapSorts k) (i.mapSorts (k ∘ g ∘ f)) :=
  (congrPositionMap List.map_map k (mapPosition₂ f g i)).trans (mapPosition₂ (g ∘ f) k i)

/-- Two substitutions with transported contexts are equal when their actual replacements agree at every position. -/
private theorem substitutionAtPositions {A : Signature.{u}} {G G' D D' : List A.SortType}
    (hG : G = G') (hD : D = D') (θ : Substitution A G D) (η : Substitution A G' D')
    (same : ∀ {a} (i : Var G a), ∃ j : Var G' a, HEq i j ∧ HEq (θ i) (η j)) : HEq θ η := by
  cases hG
  cases hD
  apply heq_of_eq
  apply Substitution.ext
  intro a i
  obtain ⟨j, hij, h⟩ := same i
  cases eq_of_heq hij
  exact eq_of_heq h

/-- The replacement at a variable's original position is its actual comparison applied to that variable. -/
theorem comparisonSubstitution_apply {A B : Signature.{u}} (c : SharedSignature A B)
    (f : A.SortType → B.SortType) (fixes : c.FixesSorts f) {G : List A.SortType} {a : A.SortType}
    (i : Var G a) :
    c.comparisonSubstitution f fixes G ((i.mapSorts f).mapSorts c.rightSort) =
      c.applyComparison f fixes a (.var (i.mapSorts c.leftSort)) := by
  unfold SharedSignature.comparisonSubstitution
  simp only [Assignment.mapSorts_apply]

/-- Transporting the argument context and position transports the comparison term at that position. -/
private theorem comparisonAtPosition {A B : Signature.{u}} (c : SharedSignature A B)
    (f : A.SortType → B.SortType) (fixes : c.FixesSorts f) {G D : List (c.comparisonSignature f).SortType}
    {a : A.SortType} (h : G = D) {i : Var G (c.leftSort a)} {j : Var D (c.leftSort a)} (hij : HEq i j) :
    HEq (c.applyComparison f fixes a (.var i)) (c.applyComparison f fixes a (.var j)) := by
  cases h
  cases eq_of_heq hij
  rfl

namespace Pair

variable {P Q : PrimitivePresentation.{u}} {S : SharedSignature P.signature Q.signature}
  {u₀ : Interpretation P.theory Q.theory} (U V : Pair S u₀)

/-- The inclusion sends an actual comparison application to the application at its retained source sort. -/
theorem inclusion_applyComparison (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target) (compatible : S.FixesSorts u₀.onSort)
    {Γ : List (U.shared.comparisonSignature U.representative.onSort).SortType}
    (s : (signature U.source).SortType) (x : Term _ Γ (U.shared.leftSort s)) :
    (U.inclusion V j₀ j₁).term (U.shared.applyComparison U.representative.onSort (U.fixes_sorts compatible) s x) =
      V.shared.applyComparison V.representative.onSort (V.fixes_sorts compatible) ((namesOfLE j₀).onSort s) ((U.inclusion V j₀ j₁).term x) := by
  classical
  by_cases hs : s ∈ Set.range U.shared.left.onSort
  · have kept := (U.fixed_inclusion_iff V j₀ s).symm.mp hs
    rw [SharedSignature.applyComparison, dif_pos hs, SharedSignature.applyComparison, dif_pos kept]
    exact SignatureNames.term_castSort _ (U.shared.fixedSort_eq U.representative.onSort (U.fixes_sorts compatible) s hs) x
  · have variableSort := mt (U.fixed_inclusion_iff V j₀ s).symm.mpr hs
    rw [SharedSignature.applyComparison, dif_neg hs, SharedSignature.applyComparison, dif_neg variableSort]
    rw [SignatureNames.term_namedApp]
    change Term.app _ _ = Term.app _ _
    congr 1
    funext a i
    cases i with
    | here => rfl
    | there j => exact nomatch j

/-- At all positions the inclusion carries the entire simultaneous substitution to the larger vocabulary. -/
theorem inclusion_comparisonSubstitution (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target) (compatible : S.FixesSorts u₀.onSort)
    (Γ : List (signature U.source).SortType) :
    HEq ((U.inclusion V j₀ j₁).mapSub (U.shared.comparisonSubstitution U.representative.onSort (U.fixes_sorts compatible) Γ))
      (V.shared.comparisonSubstitution V.representative.onSort (V.fixes_sorts compatible) (Γ.map (namesOfLE j₀).onSort)) := by
  let f := U.representative.onSort
  let g := U.shared.rightSort
  let k := (U.inclusion V j₀ j₁).onSort
  let f' := (namesOfLE j₀).onSort
  let g' := V.representative.onSort
  let k' := V.shared.rightSort
  have hG : ((Γ.map f).map g).map k = ((Γ.map f').map g').map k' := by
    simp only [List.map_map]
    rfl
  have hD : (Γ.map U.shared.leftSort).map k = (Γ.map f').map V.shared.leftSort := by
    simp only [List.map_map]
    rfl
  apply substitutionAtPositions hG hD
  intro a j
  let Question {a} (j : Var (((Γ.map f).map g).map k) a) : Prop :=
    ∃ j' : Var (((Γ.map f').map g').map k') a, HEq j j' ∧
      HEq (((U.inclusion V j₀ j₁).mapSub (U.shared.comparisonSubstitution f (U.fixes_sorts compatible) Γ)) j)
        ((V.shared.comparisonSubstitution g' (V.fixes_sorts compatible) (Γ.map f')) j')
  refine Var.forall_mapSorts k (P := @Question) ?_ j
  intro a j
  refine Var.forall_mapSorts g (P := fun i => Question (i.mapSorts k)) ?_ j
  intro a j
  refine Var.forall_mapSorts f (P := fun i => Question ((i.mapSorts g).mapSorts k)) ?_ j
  intro a i
  refine ⟨(((i.mapSorts f').mapSorts g').mapSorts k'), (mapPosition₃ f g k i).trans (mapPosition₃ f' g' k' i).symm, ?_⟩
  rw [SignatureNames.mapSub_apply, comparisonSubstitution_apply, comparisonSubstitution_apply,
    U.inclusion_applyComparison V j₀ j₁ compatible]
  exact comparisonAtPosition _ _ _ hD ((mapPosition₂ U.shared.leftSort k i).trans
    (mapPosition₂ f' V.shared.leftSort i).symm)

/-- The ambient sends an actual comparison application to the application at its retained source sort. -/
theorem ambient_applyComparison (compatible : S.FixesSorts u₀.onSort)
    {Γ : List (U.shared.comparisonSignature U.representative.onSort).SortType}
    (s : (signature U.source).SortType) (x : Term _ Γ (U.shared.leftSort s)) :
    U.ambient.term (U.shared.applyComparison U.representative.onSort (U.fixes_sorts compatible) s x) =
      S.applyComparison u₀.onSort compatible ((names U.source).onSort s) (U.ambient.term x) := by
  classical
  by_cases hs : s ∈ Set.range U.shared.left.onSort
  · have kept : (names U.source).onSort s ∈ Set.range S.left.onSort := (U.fixed_iff s).mp hs
    rw [SharedSignature.applyComparison, dif_pos hs, SharedSignature.applyComparison, dif_pos kept]
    exact SignatureNames.term_castSort _ (U.shared.fixedSort_eq U.representative.onSort (U.fixes_sorts compatible) s hs) x
  · have variableSort : (names U.source).onSort s ∉ Set.range S.left.onSort := mt (U.fixed_iff s).mpr hs
    rw [SharedSignature.applyComparison, dif_neg hs, SharedSignature.applyComparison, dif_neg variableSort]
    rw [SignatureNames.term_namedApp]
    change Term.app _ _ = Term.app _ _
    congr 1
    funext a i
    cases i with
    | here => rfl
    | there j => exact nomatch j

/-- At all positions the ambient carries the entire simultaneous substitution to the larger vocabulary. -/
theorem ambient_comparisonSubstitution (compatible : S.FixesSorts u₀.onSort)
    (Γ : List (signature U.source).SortType) :
    HEq (U.ambient.mapSub (U.shared.comparisonSubstitution U.representative.onSort (U.fixes_sorts compatible) Γ))
      (S.comparisonSubstitution u₀.onSort compatible (Γ.map (names U.source).onSort)) := by
  let f := U.representative.onSort
  let g := U.shared.rightSort
  let k := U.ambient.onSort
  let f' := (names U.source).onSort
  let g' := u₀.onSort
  let k' := S.rightSort
  have hG : ((Γ.map f).map g).map k = ((Γ.map f').map g').map k' := by
    simp only [List.map_map]
    rfl
  have hD : (Γ.map U.shared.leftSort).map k = (Γ.map f').map S.leftSort := by
    simp only [List.map_map]
    rfl
  apply substitutionAtPositions hG hD
  intro a j
  let Question {a} (j : Var (((Γ.map f).map g).map k) a) : Prop :=
    ∃ j' : Var (((Γ.map f').map g').map k') a, HEq j j' ∧
      HEq ((U.ambient.mapSub (U.shared.comparisonSubstitution f (U.fixes_sorts compatible) Γ)) j)
        ((S.comparisonSubstitution g' compatible (Γ.map f')) j')
  refine Var.forall_mapSorts k (P := @Question) ?_ j
  intro a j
  refine Var.forall_mapSorts g (P := fun i => Question (i.mapSorts k)) ?_ j
  intro a j
  refine Var.forall_mapSorts f (P := fun i => Question ((i.mapSorts g).mapSorts k)) ?_ j
  intro a i
  refine ⟨(((i.mapSorts f').mapSorts g').mapSorts k'), (mapPosition₃ f g k i).trans (mapPosition₃ f' g' k' i).symm, ?_⟩
  rw [SignatureNames.mapSub_apply, comparisonSubstitution_apply, comparisonSubstitution_apply,
    U.ambient_applyComparison compatible]
  exact comparisonAtPosition _ _ _ hD ((mapPosition₂ U.shared.leftSort k i).trans
    (mapPosition₂ f' S.leftSort i).symm)

end Pair
end SHIGURE.SemanticChanges.ComparisonContext
