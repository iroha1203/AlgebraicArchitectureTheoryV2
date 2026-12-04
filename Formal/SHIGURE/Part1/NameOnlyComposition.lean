import Formal.SHIGURE.Part1.NameOnlyModelReadout

/-! # Quotient composition and full reducts of typed primitive names

Literal name substitution is compared with the actual interpretation by proof
trees. These comparisons establish identity and composition in the quotient
category. Its actual model functor then supplies the corresponding equalities
of complete structures, including relations, partial operations and quantities.
-/

universe u

namespace SHIGURE

open CategoryTheory

namespace SignatureNames

variable {K L M : Signature.{u}} {T : Theory.{u}}

/-- Input transport of a renaming acts by the inverse context transport.
This helper exposes the argument positions used in the composition proof. -/
private theorem cast_renaming_apply {S : Type u} {Λ Δ Γ : List S}
    (h : Λ = Δ) (ρ : Renaming Λ Γ) {s : S} (i : Var Δ s) :
    (show Renaming Δ Γ from h ▸ ρ) i = ρ (Renaming.castContext h.symm i) := by
  cases h
  rfl

/-- Two arity transports and two sort maps preserve every input position.
Both equalities are the arity data carried by the input name maps. -/
private theorem renaming_twice {S V W : Type u} (f : S → V) (g : V → W)
    {Λ Γ : List S} {Δ : List V} {E : List W}
    (h : Λ.map f = Δ) (k : Δ.map g = E) (ρ : Renaming Λ Γ) :
    @Eq (Renaming E (Γ.map (g ∘ f)))
      (Renaming.comp (Renaming.castContext List.map_map)
        (show Renaming E ((Γ.map f).map g) from k ▸
          Renaming.mapSorts g (show Renaming Δ (Γ.map f) from h ▸ ρ.mapSorts f)))
      (show Renaming E (Γ.map (g ∘ f)) from
        ((List.map_map (l := Λ) (f := f) (g := g)).symm.trans
          ((congrArg (List.map g) h).trans k)) ▸ ρ.mapSorts (g ∘ f)) := by
  cases h
  cases k
  apply Renaming.ext_mapSorts g
  refine @Var.forall_mapSorts S V Λ f (fun {_} i =>
    Renaming.castContext List.map_map
        (Renaming.mapSorts g (Renaming.mapSorts f ρ) (i.mapSorts g)) =
      (show Renaming ((Λ.map f).map g) (Γ.map (g ∘ f)) from
        ((List.map_map (l := Λ) (f := f) (g := g)).symm) ▸
          ρ.mapSorts (g ∘ f)) (i.mapSorts g)) ?_
  intro s i
  simp only [Renaming.mapSorts_apply, cast_renaming_apply,
    Renaming.castContext_mapSorts_twice]

/-- Output-sort transports retain the same variable through two name maps.
This helper is also used for operation graphs of partial and quantity symbols. -/
private theorem variable_twice {S V W : Type u} (f : S → V) (g : V → W)
    {Γ : List S} {s : S} {t : V} {w : W}
    (h : f s = t) (k : g t = w) (x : Var Γ s) :
    Renaming.castContext List.map_map (k ▸ ((h ▸ x.mapSorts f).mapSorts g)) =
      ((congrArg g h).trans k) ▸ x.mapSorts (g ∘ f) := by
  cases h
  cases k
  exact Renaming.castContext_mapSorts_twice f g x

/-- Identity input transport preserves the original ordered arguments.
This is a syntactic helper for the identity name interpretation. -/
private theorem renaming_identity {S : Type u} {Λ Γ : List S} (ρ : Renaming Λ Γ) :
    @Eq (Renaming Λ (Γ.map id))
      (show Renaming Λ (Γ.map id) from (List.map_id Λ) ▸ ρ.mapSorts id)
      (fun i => (ρ i).mapSorts id) := by
  funext s i
  simp only [cast_renaming_apply, ← Renaming.mapSorts_id_eq_castContext,
    Renaming.mapSorts_apply]

/-- The literal identity name substitution retains every positive formula.
Its context uses the identity map, so the original positions are retyped. -/
theorem formula_identity {Γ : List K.SortType} (p : Formula K Γ) :
    (identity K).formula p = p.rename (fun i => i.mapSorts id) := by
  induction p with
  | @atom Γ a =>
    cases a with
    | eq x y => rfl
    | rel r ρ =>
      exact congrArg (fun σ : Renaming (K.relInputs r) (Γ.map id) =>
        Formula.atom (.rel r σ)) (renaming_identity ρ)
    | domain p ρ =>
      exact congrArg (fun σ : Renaming (K.partialArity p).inputs (Γ.map id) =>
        Formula.atom (.domain p σ)) (renaming_identity ρ)
    | graph op ρ y =>
      cases op with
      | total f =>
        exact congrArg (fun σ : Renaming (K.totalArity f).inputs (Γ.map id) =>
          Formula.atom (.graph (.total f) σ (y.mapSorts id))) (renaming_identity ρ)
      | partialOp p =>
        exact congrArg (fun σ : Renaming (K.partialArity p).inputs (Γ.map id) =>
          Formula.atom (.graph (.partialOp p) σ (y.mapSorts id))) (renaming_identity ρ)
      | quantity q =>
        exact congrArg (fun σ : Renaming (K.quantityArity q).inputs (Γ.map id) =>
          Formula.atom (.graph (.quantity q) σ (y.mapSorts id))) (renaming_identity ρ)
  | truth => rfl
  | falsehood => rfl
  | conj p q hp hq => simpa only [formula_conj, Formula.rename_conj] using congrArg₂ Formula.conj hp hq
  | disj p q hp hq => simpa only [formula_disj, Formula.rename_disj] using congrArg₂ Formula.disj hp hq
  | @ex Γ s p hp =>
    have lifted : @Eq (Renaming (s :: Γ) (s :: Γ.map id))
        (@Renaming.lift K.SortType Γ (Γ.map id) s (fun i => i.mapSorts id))
        (fun i => i.mapSorts id) := by
      funext t i
      cases i <;> rfl
    simpa only [formula_ex, Formula.rename_ex, lifted] using congrArg Formula.ex hp

/-- Literal name substitution sends an operation graph to its named graph.
This API exposes both arity transports for the quotient composition proof. -/
theorem formula_graph (n : SignatureNames K L) {Γ : List K.SortType}
    (op : Operation K) (ρ : Renaming op.arity.inputs Γ) (y : Var Γ op.arity.output) :
    n.formula (.atom (.graph op ρ y)) = Formula.atom
      (.graph (n.operation op)
        (congrArg Arity.inputs (n.operationArity op) ▸ ρ.mapSorts n.onSort)
        (congrArg Arity.output (n.operationArity op) ▸ y.mapSorts n.onSort)) := rfl

/-- Literal composite name substitution is successive substitution with the
canonical context transport. No primitive family is removed from the source. -/
theorem formula_comp (g : SignatureNames L M) (f : SignatureNames K L)
    {Γ : List K.SortType} (p : Formula K Γ) :
    (g.comp f).formula p = (g.formula (f.formula p)).castContext (List.map_map (l := Γ) (f := f.onSort) (g := g.onSort)) := by
  induction p with
  | @atom Γ a =>
    cases a with
    | eq x y =>
      change Formula.atom (sig := M) (Γ := Γ.map (g.onSort ∘ f.onSort)) (.eq (x.mapSorts (g.onSort ∘ f.onSort))
        (y.mapSorts (g.onSort ∘ f.onSort))) =
        (Formula.atom (.eq ((x.mapSorts f.onSort).mapSorts g.onSort)
          ((y.mapSorts f.onSort).mapSorts g.onSort))).castContext (List.map_map (l := Γ) (f := f.onSort) (g := g.onSort))
      simp only [Formula.castContext_eq_rename, Formula.rename_atom, Atomic.rename_eq,
        Renaming.castContext_mapSorts_twice]
    | rel r ρ =>
      change Formula.atom (sig := M) (Γ := Γ.map (g.onSort ∘ f.onSort)) (.rel (g.onRel (f.onRel r)) ((g.comp f).relInputs r ▸
        ρ.mapSorts (g.onSort ∘ f.onSort))) =
        (Formula.atom (.rel (g.onRel (f.onRel r)) (g.relInputs (f.onRel r) ▸
          (Renaming.mapSorts g.onSort (show Renaming (L.relInputs (f.onRel r))
            (Γ.map f.onSort) from f.relInputs r ▸ ρ.mapSorts f.onSort))))).castContext (List.map_map (l := Γ) (f := f.onSort) (g := g.onSort))
      rw [Formula.castContext_eq_rename, Formula.rename_atom, Atomic.rename_rel]
      apply congrArg Formula.atom
      apply congrArg (Atomic.rel _)
      exact (renaming_twice f.onSort g.onSort (f.relInputs r) (g.relInputs _) ρ).symm
    | domain p ρ =>
      change Formula.atom (sig := M) (Γ := Γ.map (g.onSort ∘ f.onSort)) (.domain (g.onPartial (f.onPartial p))
        (congrArg Arity.inputs ((g.comp f).partialArity p) ▸
          ρ.mapSorts (g.onSort ∘ f.onSort))) =
        (Formula.atom (.domain (g.onPartial (f.onPartial p))
          (congrArg Arity.inputs (g.partialArity (f.onPartial p)) ▸
            (Renaming.mapSorts g.onSort (show Renaming (L.partialArity (f.onPartial p)).inputs
            (Γ.map f.onSort) from congrArg Arity.inputs (f.partialArity p) ▸ ρ.mapSorts f.onSort))))).castContext (List.map_map (l := Γ) (f := f.onSort) (g := g.onSort))
      rw [Formula.castContext_eq_rename, Formula.rename_atom, Atomic.rename_domain]
      apply congrArg Formula.atom
      apply congrArg (Atomic.domain _)
      exact (renaming_twice f.onSort g.onSort (congrArg Arity.inputs (f.partialArity p))
        (congrArg Arity.inputs (g.partialArity _)) ρ).symm
    | graph op ρ y =>
      rw [formula_graph, formula_graph, formula_graph]
      rw [Formula.castContext_eq_rename, Formula.rename_atom, Atomic.rename_graph]
      cases op <;>
        apply congrArg Formula.atom <;>
        apply congrArg₂ (Atomic.graph _) <;>
        first
        | exact (renaming_twice f.onSort g.onSort (congrArg Arity.inputs (f.operationArity _))
            (congrArg Arity.inputs (g.operationArity _)) ρ).symm
        | exact (variable_twice f.onSort g.onSort (congrArg Arity.output (f.operationArity _))
            (congrArg Arity.output (g.operationArity _)) y).symm
  | truth => simp only [formula_truth, Formula.castContext_truth]
  | falsehood => simp only [formula_falsehood, Formula.castContext_falsehood]
  | conj p q hp hq => simpa only [formula_conj, Formula.castContext_conj] using congrArg₂ Formula.conj hp hq
  | disj p q hp hq => simpa only [formula_disj, Formula.castContext_disj] using congrArg₂ Formula.disj hp hq
  | ex p hp => simpa only [formula_ex, Formula.castContext_ex] using congrArg Formula.ex hp

/-- The actual identity name interpretation represents the categorical identity,
using primitive derivations and the identity translation comparison. -/
theorem theoryHom_identity (K : Signature.{u}) : (identity K).theoryHom = 𝟙 K.emptyTheory := by
  apply (Theory.ofInterpretation_eq_iff _ (Interpretation.identity K.emptyTheory)).2
  refine Interpretation.Equivalent.of_translation rfl (Translation.Equivalent.of_formula ?_)
  intro Γ p
  have named := (identity K).formulaComparison (T := K.emptyTheory) p
  rw [formula_identity] at named
  exact (Derivation.Equivalent.of_derivations named.1 named.2).trans
    (Translation.identityFormula_equivalent (T := K.emptyTheory) p).symm

/-- Typed name composition is actual composition in the theory quotient, with
an arbitrary ambient target theory and all primitive families retained. -/
theorem ambientHom_comp (g : SignatureNames L T.signature) (f : SignatureNames K L) :
    (g.comp f).ambientHom = f.theoryHom ≫ g.ambientHom := by
  apply (Theory.ofInterpretation_eq_iff _
    ((g.toInterpretation (T := T)).comp (f.toInterpretation (T := L.emptyTheory)))).2
  refine Interpretation.Equivalent.of_translation rfl (Translation.Equivalent.of_formula ?_)
  intro Γ p
  have composed := (g.comp f).formulaComparison (T := T) p
  have first := f.formulaComparison (T := L.emptyTheory) p
  have translated := (g.toInterpretation (T := T)).translate_equivalent
    (Derivation.Equivalent.of_derivations first.1 first.2)
  have second := g.formulaComparison (T := T) (f.formula p)
  have successive := translated.trans (Derivation.Equivalent.of_derivations second.1 second.2)
  have literal : Derivation.Equivalent T ((g.comp f).toTranslation.formula p)
      ((g.toTranslation.formula (f.toTranslation.formula p)).castContext
        (List.map_map (l := Γ) (f := f.onSort) (g := g.onSort))) := by
    have successiveCast := successive.castContext (List.map_map (l := Γ)
      (f := f.onSort) (g := g.onSort))
    rw [← formula_comp g f p] at successiveCast
    exact (Derivation.Equivalent.of_derivations composed.1 composed.2).trans successiveCast.symm
  exact literal.trans (g.toTranslation.comp_formula_equivalent
    (S := K.emptyTheory) (T := L.emptyTheory) (U := T) f.toTranslation p).symm

/-- In the empty-Law special case, name arrows compose in the same quotient category. -/
theorem theoryHom_comp (g : SignatureNames L M) (f : SignatureNames K L) :
    (g.comp f).theoryHom = f.theoryHom ≫ g.theoryHom :=
  ambientHom_comp (T := M.emptyTheory) g f

/-- The complete typed-name reduct along the identity equals its structure.
The equality is read from the proved quotient identity by the actual pullback. -/
theorem restrict_identity (A : Structure K) : (identity K).restrict A = A := by
  erw [← ambientHom_pullback_obj_restrict (T := K.emptyTheory) (identity K) A.emptyModel]
  change ((Theory.modelPullback (identity K).theoryHom).obj A.emptyModel).obj = A
  rw [theoryHom_identity, Theory.modelPullback_id]
  rfl

/-- The complete reduct along a composite equals the iterated complete reduct.
The result follows from the quotient composition law and actual model pullback. -/
theorem restrict_comp (g : SignatureNames L M) (f : SignatureNames K L) (A : Structure M) :
    (g.comp f).restrict A = f.restrict (g.restrict A) := by
  erw [← ambientHom_pullback_obj_restrict (T := M.emptyTheory) (g.comp f) A.emptyModel]
  change ((Theory.modelPullback (g.comp f).theoryHom).obj A.emptyModel).obj = _
  rw [theoryHom_comp, Theory.modelPullback_comp]
  change ((Theory.modelPullback f.theoryHom).obj
    ((Theory.modelPullback g.theoryHom).obj A.emptyModel)).obj = _
  erw [ambientHom_pullback_obj_restrict (T := L.emptyTheory) f]
  erw [ambientHom_pullback_obj_restrict (T := M.emptyTheory) g]
  rfl

end SignatureNames
end SHIGURE
