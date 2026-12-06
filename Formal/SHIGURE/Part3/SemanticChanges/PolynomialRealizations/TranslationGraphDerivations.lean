import Formal.SHIGURE.Part1.TranslationComparison

/-! # Explicit written trees for strict and translated value graphs

## Implementation notes

The existing sequential-witness constructors give the same two trees as the
strict graph comparison. They are returned as data, before forgetting them
to mutual derivability. Translation is the original recursion on `Term`;
the retyped-position recursion also returns data, including when the sort
map identifies sorts. No tree is selected from a proposition or semantic
implication, so declaration-support consumers can inspect these constructions.
-/

universe u v

namespace SHIGURE.Derivation

variable {T : Theory.{u}} {Γ E Λ : List T.signature.SortType} {s : T.signature.SortType}

/-- Written forward and backward strict-graph trees, retaining the original
sequential witness constructors instead of choosing from mutual derivability. -/
def strictGraphDerivations (replacement : Term T.signature Λ s)
    (args : ∀ {t}, Var Λ t → Term T.signature Γ t)
    (ambient : Renaming Γ E) (y : Var E s) :
    Derivation T ((replacement.applyStrict args).graphAt ambient y)
        (Formula.existsMany Λ
          ((Formula.conjoin Λ fun i => (args i).graphAt
            (Renaming.comp (Var.shift Λ) ambient) (i.inLeft E)).conj
              (replacement.graphAt (Var.inLeft E) (y.shift Λ)))) ×
      Derivation T (Formula.existsMany Λ
          ((Formula.conjoin Λ fun i => (args i).graphAt
            (Renaming.comp (Var.shift Λ) ambient) (i.inLeft E)).conj
              (replacement.graphAt (Var.inLeft E) (y.shift Λ))))
        ((replacement.applyStrict args).graphAt ambient y) := by
  let condition : ∀ {t}, Var Λ t → Formula T.signature (t :: E) :=
    fun i => (args i).graphAt (fun j => .there (ambient j)) .here
  let body := (replacement.rename (Var.inLeft Γ)).graphAt
    (Renaming.liftMany ambient Λ) (y.shift Λ)
  let premises := (Formula.witnessConjunction Λ condition).conj body
  let sequence := Formula.sequentialWitnesses Λ condition body
  let values : Renaming Λ (Λ ++ E) := Var.inLeft E
  let lift : Renaming E (Λ ++ E) := Var.shift Λ
  have useWitnesses : Derivation T premises ((Formula.existsMany Λ premises).rename lift) := by
    simpa only [values, lift, Renaming.append_blocks, Formula.rename_id] using
      (existsManyIntroAlong (T := T) values lift premises)
  have forward : Derivation T sequence (Formula.existsMany Λ premises) :=
    .cut (.andIntro (.truth _) (.refl _))
      (sequentialElimWith Λ condition (.cut (.andRight _ _) useWitnesses))
  have reintroduce : Derivation T premises (sequence.rename lift) := by
    simpa only [values, lift, Renaming.append_blocks, Formula.rename_id] using
      (sequentialIntro (T := T) Λ condition body values lift)
  have backward : Derivation T (Formula.existsMany Λ premises) sequence :=
    existsManyElim reintroduce
  have sameBody :
      @Renaming.comp T.signature.SortType Λ (Λ ++ Γ) (Λ ++ E)
        (Renaming.liftMany ambient Λ) (Var.inLeft Γ) = (fun {_} i => i.inLeft E) := by
    funext t i
    exact Renaming.liftMany_inLeft ambient i
  rw [Term.applyStrict_eq_letArguments, Term.letArguments_graphAt]
  constructor
  · simpa only [sequence, premises, condition, body, Formula.witnessConjunction_eq_conjoin,
      Term.graphAt_rename, Term.graphAt_renameTerm, sameBody] using forward
  · simpa only [sequence, premises, condition, body, Formula.witnessConjunction_eq_conjoin,
      Term.graphAt_rename, Term.graphAt_renameTerm, sameBody] using backward

end SHIGURE.Derivation

namespace SHIGURE.Translation

/-- Reindex position-indexed data by the original head/tail recursion, without
eliminating the proposition that every retyped position has a preimage. -/
private def mappedPositionData {A B : Type u} {Γ : List A} (f : A → B)
    {C : ∀ {s}, Var (Γ.map f) s → Type v}
    (atOriginal : ∀ {s} (i : Var Γ s), C (i.mapSorts f)) :
    ∀ {s} (i : Var (Γ.map f) s), C i := by
  induction Γ with
  | nil => intro s i; exact nomatch i
  | cons a Γ ih =>
    intro s i
    cases i with
    | here => exact atOriginal .here
    | there i => exact ih (C := fun j => C (.there j)) (fun j => atOriginal (.there j)) i

variable {S T : Theory.{u}} {f : S.signature.SortType → T.signature.SortType}

/-- The actual forward graph-translation tree for every original term,
including strict bindings and noninjective sort reindexing. -/
noncomputable def translationGraphDerivation (tr : Translation S.signature T.signature f)
    {Γ : List S.signature.SortType} {s : S.signature.SortType} (t : Term S.signature Γ s) :
    ∀ {E : List S.signature.SortType} (ambient : Renaming Γ E) (out : Var E s),
      Derivation T ((tr.term t).graphAt (ambient.mapSorts f) (out.mapSorts f))
        (tr.formula (t.graphAt ambient out)) := by
  induction t with
  | var i =>
    intro E ambient out
    simp only [term_var, Term.graphAt_var, formula_atom, atomic_eq, Renaming.mapSorts_apply]
    exact .refl _
  | @app Γ op args ih =>
    intro E ambient out
    let Λ := op.arity.inputs
    let images : ∀ {s}, Var (Λ.map f) s → Term T.signature (Γ.map f) s :=
      Var.reindex f (fun i => tr.term (args i))
    have strict := (Derivation.strictGraphDerivations (T := T) (tr.operation op) images
      (ambient.mapSorts f) (out.mapSorts f)).1
    rw [term_app]
    refine .cut strict ?_
    simp only [Term.graphAt_app, formula_existsMany, formula_conj, Formula.rename_conj]
    apply Derivation.existsManyMono
    apply Derivation.andMono
    · rw [formula_conjoin, Formula.rename_conjoin]
      let componentType : ∀ {s}, Var (Λ.map f) s → Type u :=
        fun i => Derivation T
            ((images i).graphAt (Renaming.comp (Var.shift (Λ.map f)) (ambient.mapSorts f))
              (i.inLeft (E.map f)))
            ((Var.reindex f (C := fun _ => Formula T.signature ((Λ ++ E).map f))
              (fun j => tr.formula ((args j).graphAt
                (Renaming.comp (Var.shift Λ) ambient) (j.inLeft E))) i).rename
                  (Renaming.mapAppend f Λ))
      have atOriginal : ∀ {s} (i : Var Λ s), componentType (i.mapSorts f) := by
        intro s i
        simp only [componentType, images, Var.reindex_mapSorts]
        have tree := ih i (Renaming.comp (Var.shift Λ) ambient) (i.inLeft E)
        simpa only [Term.graphAt_rename, Renaming.mapAppend_comp_mapSorts_shift,
          Renaming.mapAppend_inLeft] using tree.rename (Renaming.mapAppend f Λ)
      have component : ∀ {s} (i : Var (Λ.map f) s), componentType i :=
        mappedPositionData (Γ := Λ) f (C := componentType) atOriginal
      exact Derivation.conjoinIntro _ (fun i => .cut (Derivation.conjoinAt _ i) (component i))
    · simp only [formula_atom, atomic_graphAt, Term.graphAt_rename,
        Renaming.mapAppend_comp_mapSorts_inLeft, Renaming.mapAppend_shift]
      exact .refl _
  | @letBind Γ b s init body hi hb =>
    intro E ambient out
    have shifted :
        @Renaming.mapSorts S.signature.SortType T.signature.SortType Γ (b :: E) f
          (fun i => Var.there (ambient i)) =
          (fun {_} i => Var.there (t := f b) ((ambient.mapSorts f) i)) := by
      apply Renaming.ext_mapSorts f
      intro t i
      simp only [Renaming.mapSorts_apply]
      rfl
    simp only [term_letBind, Term.graphAt_letBind, formula_ex, formula_conj]
    apply Derivation.existsMono
    apply Derivation.andMono
    · simpa only [shifted, Var.mapSorts_here] using hi (fun i => .there (ambient i)) .here
    · simpa only [Renaming.mapSorts_lift, Var.mapSorts_there] using
        hb (Renaming.lift ambient) (.there out)

end SHIGURE.Translation
