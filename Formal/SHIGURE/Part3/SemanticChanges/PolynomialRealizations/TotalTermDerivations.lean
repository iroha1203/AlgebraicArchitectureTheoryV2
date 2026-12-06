import Formal.SHIGURE.Part1.StrictArguments
import Formal.SHIGURE.Part1.ContextSelectedTerms
import Formal.SHIGURE.Part1.RestrictedEvaluation

/-! # Written derivations for total polynomial replacement terms

## Implementation notes

The terms and proof trees are the original Part I data. Finite argument
witnesses are packed by the existing positive inference rules. Primitive
totality then provides an output, and `useBoundValues` reconstructs the
application graph. Congruence shares the same witnessed argument values on
both sides. No semantic satisfaction hypothesis is converted into a proof.
-/

universe u

noncomputable section

namespace SHIGURE.Declaration

variable {P : PrimitivePresentation.{u}} {Γ Δ : List P.signature.SortType}
  {p q r : Formula P.signature Γ}

/-- A cut adds no declaration beyond those of its two written premise trees. -/
theorem derivation_cut_subset (a : Derivation P.theory p q) (b : Derivation P.theory q r) :
    derivation (.cut a b) ⊆ derivation a ∪ derivation b := by
  have ha := lawBody_subset_derivationOf (P := P) Subtype.val a
  have hb := lawBody_subset_derivationOf (P := P) Subtype.val b
  change ((sorts Γ ∪ formula p) ∪ formula r) ∪ (derivation a ∪ derivation b) ⊆ _
  apply Set.union_subset _ Set.Subset.rfl
  intro d hd
  rcases hd with (hd | hd) | hd
  · exact Or.inl (ha (Or.inl (Or.inl hd)))
  · exact Or.inl (ha (Or.inl (Or.inr hd)))
  · exact Or.inr (hb (Or.inr hd))

/-- Conjunction introduction adds no declarations beyond its actual premise trees. -/
theorem derivation_andIntro_subset (a : Derivation P.theory r p)
    (b : Derivation P.theory r q) :
    derivation (.andIntro a b) ⊆ derivation a ∪ derivation b := by
  have ha := lawBody_subset_derivationOf (P := P) Subtype.val a
  have hb := lawBody_subset_derivationOf (P := P) Subtype.val b
  change ((sorts Γ ∪ formula r) ∪ (formula p ∪ formula q)) ∪
    (derivation a ∪ derivation b) ⊆ _
  apply Set.union_subset _ Set.Subset.rfl
  intro d hd
  rcases hd with (hd | hd) | hd | hd
  · exact Or.inl (ha (Or.inl (Or.inl hd)))
  · exact Or.inl (ha (Or.inl (Or.inr hd)))
  · exact Or.inl (ha (Or.inr hd))
  · exact Or.inr (hb (Or.inr hd))

/-- A finite conjunction uses only its antecedent and the actual supplied
component trees. The empty list retains the antecedent's free sorts. -/
theorem derivation_conjoinIntro_subset {V : Set (Declaration P)}
    (hp : formulaSupport p ⊆ V) :
    ∀ (Λ : List P.signature.SortType)
      (ps : ∀ {s}, Var Λ s → Formula P.signature Γ)
      (trees : ∀ {s} (i : Var Λ s), Derivation P.theory p (ps i)),
      (∀ {s} (i : Var Λ s), derivation (trees i) ⊆ V) →
        derivation (Derivation.conjoinIntro ps trees) ⊆ V := by
  intro Λ
  induction Λ with
  | nil =>
    intro ps trees kept
    change (formulaSupport p ∪ ∅) ∪ ∅ ⊆ V
    simpa only [Set.union_empty] using hp
  | cons s Λ ih =>
    intro ps trees kept
    change derivation (.andIntro (trees .here)
      (Derivation.conjoinIntro (fun i => ps (.there i)) (fun i => trees (.there i)))) ⊆ V
    apply (derivation_andIntro_subset _ _).trans
    exact Set.union_subset (kept .here)
      (ih (fun i => ps (.there i)) (fun i => trees (.there i)) (fun i => kept (.there i)))

/-- Renaming retains the child's references and adds only the target free sorts. -/
theorem derivation_rename_subset (ρ : Renaming Γ Δ) (a : Derivation P.theory p q) :
    derivation (a.rename ρ) ⊆ sorts Δ ∪ derivation a := by
  have ha := lawBody_subset_derivationOf (P := P) Subtype.val a
  change ((sorts Δ ∪ formula (p.rename ρ)) ∪ formula (q.rename ρ)) ∪ derivation a ⊆ _
  rw [formula_rename, formula_rename]
  intro d hd
  rcases hd with ((hd | hd) | hd) | hd
  · exact Or.inl hd
  · exact Or.inr (ha (Or.inl (Or.inr hd)))
  · exact Or.inr (ha (Or.inr hd))
  · exact Or.inr hd

/-- Existential elimination drops its witnessed sort and adds no declarations. -/
theorem derivation_existsElim_subset {s : P.signature.SortType}
    {body : Formula P.signature (s :: Γ)} {guard goal : Formula P.signature Γ}
    (a : Derivation P.theory ((guard.rename (fun i => .there i)).conj body)
      (goal.rename (fun i => .there i))) : derivation (.existsElim a) ⊆ derivation a := by
  have ha := lawBody_subset_derivationOf (P := P) Subtype.val a
  have hsorts : sorts Γ ⊆ sorts (s :: Γ) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, List.mem_cons_of_mem s ht, rfl⟩
  have hs : Declaration.sort s ∈ sorts (P := P) (s :: Γ) :=
    sort_mem_sorts (List.mem_cons_self ..)
  change ((sorts Γ ∪ (formula guard ∪ ({Declaration.sort s} ∪ formula body))) ∪
    formula goal) ∪ derivation a ⊆ derivation a
  apply Set.union_subset _ Set.Subset.rfl
  change ((sorts (s :: Γ) ∪
    (formula (guard.rename (fun i => .there i)) ∪ formula body)) ∪
      formula (goal.rename (fun i => .there i))) ⊆ derivation a at ha
  rw [formula_rename, formula_rename] at ha
  intro d hd
  rcases hd with (hd | hd | hd | hd) | hd
  · exact ha (Or.inl (Or.inl (hsorts hd)))
  · exact ha (Or.inl (Or.inr (Or.inl hd)))
  · exact ha (Or.inl (Or.inl ((Set.singleton_subset_iff.mpr hs) hd)))
  · exact ha (Or.inl (Or.inr (Or.inr hd)))
  · exact ha (Or.inr hd)

/-- Plain existential elimination keeps only declarations already present
in its original body-to-conclusion tree. -/
theorem derivation_existsElimPlain_subset {s : P.signature.SortType}
    {body : Formula P.signature (s :: Γ)} {goal : Formula P.signature Γ}
    (a : Derivation P.theory body (goal.rename (fun i => .there i))) :
    derivation (Derivation.existsElimPlain a) ⊆ derivation a := by
  have root := lawBody_subset_derivationOf (P := P) Subtype.val a
  change (sorts (s :: Γ) ∪ formula body) ∪
    formula (goal.rename (fun i => .there i)) ⊆ derivation a at root
  have hb : sorts (s :: Γ) ∪ formula body ⊆ derivation a :=
    Set.subset_union_left.trans root
  have hbody : formula body ⊆ derivation a := Set.subset_union_right.trans hb
  have hΓ : sorts Γ ⊆ derivation a := by
    rintro _ ⟨t, ht, rfl⟩
    exact hb (Or.inl ⟨t, List.mem_cons_of_mem s ht, rfl⟩)
  have hs : Declaration.sort s ∈ derivation a :=
    hb (Or.inl (sort_mem_sorts (List.mem_cons_self ..)))
  have hex : formulaSupport body.ex ⊆ derivation a :=
    Set.union_subset hΓ (Set.union_subset (Set.singleton_subset_iff.mpr hs) hbody)
  have htruth : derivation (Derivation.truth (T := P.theory) body.ex) ⊆ derivation a := by
    change ((sorts Γ ∪ formula body.ex) ∪ ∅) ∪ ∅ ⊆ derivation a
    simpa only [Set.union_empty] using hex
  have hrefl : derivation (Derivation.refl (T := P.theory) body.ex) ⊆ derivation a := by
    change ((sorts Γ ∪ formula body.ex) ∪ formula body.ex) ∪ ∅ ⊆ derivation a
    exact Set.union_subset (Set.union_subset hex (Set.subset_union_right.trans hex))
      (Set.empty_subset _)
  have hright : derivation (Derivation.andRight (T := P.theory)
      (Formula.truth.rename (fun i => Var.there (t := s) i)) body) ⊆ derivation a := by
    change ((sorts (s :: Γ) ∪ (∅ ∪ formula body)) ∪ formula body) ∪ ∅ ⊆ derivation a
    simpa only [Set.empty_union, Set.union_empty] using Set.union_subset hb hbody
  unfold Derivation.existsElimPlain
  apply (derivation_cut_subset _ _).trans
  exact Set.union_subset
    ((derivation_andIntro_subset _ _).trans (Set.union_subset htruth hrefl))
    ((derivation_existsElim_subset _).trans
      ((derivation_cut_subset _ _).trans (Set.union_subset hright Set.Subset.rfl)))

/-- Rewriting only a sequent's antecedent does not replace its written tree. -/
theorem derivation_cast_input {p' : Formula P.signature Γ} (same : p = p')
    (a : Derivation P.theory p q) :
    derivation (cast (congrArg (fun b => Derivation P.theory b q) same) a) =
      derivation a := by
  cases same
  rfl

/-- Rewriting only a sequent's conclusion retains every original tree node. -/
theorem derivation_cast_output {q' : Formula P.signature Γ} (same : q = q')
    (a : Derivation P.theory p q) :
    derivation (cast (congrArg (fun b => Derivation P.theory p b) same) a) =
      derivation a := by
  cases same
  rfl

/-- The conclusion's direct support is included in the original tree's support. -/
theorem formulaSupport_conclusion_subset_derivation (a : Derivation P.theory p q) :
    formulaSupport q ⊆ derivation a :=
  (formulaSupport_conclusion_subset_lawBody (⟨Γ, p, q⟩ : Law P.signature)).trans
    (lawBody_subset_derivationOf Subtype.val a)

/-- Existential introduction using a literal variable retains the selected declaration support. -/
private theorem literalExistsIntro_supported {s : P.signature.SortType}
    (U : DeclarationContext P) (body : Formula P.signature (s :: Γ)) (x : Var Γ s)
    (h : formulaSupport (body.rename (Renaming.openHead x)) ⊆ U.declarations) :
    derivation (Derivation.existsIntro (T := P.theory) body x) ⊆ U.declarations := by
  have hs : Declaration.sort s ∈ U.declarations :=
    h (Or.inl (sort_mem_sorts x.sort_mem))
  have hbody : formula body ⊆ U.declarations := by
    rw [formulaSupport_eq, formula_rename] at h
    exact Set.subset_union_right.trans h
  have hΓ := (sorts_subset_formulaSupport _).trans h
  change ((sorts Γ ∪ formula (body.rename (Renaming.openHead x))) ∪
    formula body.ex) ∪ ∅ ⊆ U.declarations
  rw [Set.union_empty, formula_rename, formula_ex]
  exact Set.union_subset (Set.union_subset hΓ hbody)
    (Set.union_subset (Set.singleton_subset_iff.mpr hs) hbody)

/-- One explicit witness uses only the instantiated body's declarations. -/
theorem derivation_existsIntroAlong_supported {s : P.signature.SortType}
    (U : DeclarationContext P) (ambient : Renaming Γ Δ) (x : Var Δ s)
    (body : Formula P.signature (s :: Γ))
    (h : formulaSupport (body.rename (Renaming.cons x ambient)) ⊆ U.declarations) :
    derivation (Derivation.existsIntroAlong (T := P.theory) ambient x body) ⊆ U.declarations := by
  let a := Derivation.existsIntro (T := P.theory) (body.rename (Renaming.lift ambient)) x
  have same : (body.rename (Renaming.lift ambient)).rename (Renaming.openHead x) =
      body.rename (Renaming.cons x ambient) := by
    rw [Formula.rename_comp, Renaming.openHead_comp_lift]
  have ha : derivation a ⊆ U.declarations := by
    apply literalExistsIntro_supported U _ x
    exact Eq.mpr (congrArg (fun φ : Formula P.signature Δ =>
      formulaSupport φ ⊆ U.declarations) same) h
  have tree : Derivation.existsIntroAlong (T := P.theory) ambient x body =
      cast (congrArg (fun b => Derivation P.theory b
        ((body.rename (Renaming.lift ambient)).ex)) same) a := rfl
  rw [tree, derivation_cast_input same]
  exact ha

end SHIGURE.Declaration

namespace SHIGURE.Derivation

variable {T : Theory.{u}} {Γ Δ : List T.signature.SortType}

/-- Introduce the supplied witnesses one at a time, without building the
opposite witness comparison or mapping a tree through existential blocks. -/
def existsManyIntroAlongDirect : {Λ : List T.signature.SortType} →
    (values : Renaming Λ Δ) → (ambient : Renaming Γ Δ) →
    (body : Formula T.signature (Λ ++ Γ)) →
    Derivation T (body.rename (Renaming.append values ambient))
      ((Formula.existsMany Λ body).rename ambient)
  | [], _, ambient, body => .refl (body.rename ambient)
  | _ :: _, values, ambient, body =>
    .cut (existsIntroAlong (T := T)
      (Renaming.append (fun i => values (.there i)) ambient) (values .here) body)
      (existsManyIntroAlongDirect (fun i => values (.there i)) ambient body.ex)

/-- The direct finite witness tree is supported by its actual filled body,
including every free sort, also for an empty witness list. -/
theorem existsManyIntroAlongDirect_supported {P : PrimitivePresentation.{u}}
    (U : DeclarationContext P) :
    ∀ {Λ Γ Δ : List P.signature.SortType} (values : Renaming Λ Δ)
      (ambient : Renaming Γ Δ) (body : Formula P.signature (Λ ++ Γ)),
      Declaration.formulaSupport (body.rename (Renaming.append values ambient)) ⊆ U.declarations →
      Declaration.derivation (existsManyIntroAlongDirect (T := P.theory)
        values ambient body) ⊆ U.declarations := by
  intro Λ
  induction Λ with
  | nil =>
    intro Γ Δ values ambient body h
    change ((Declaration.sorts Δ ∪ Declaration.formula (body.rename ambient)) ∪
      Declaration.formula (body.rename ambient)) ∪ ∅ ⊆ U.declarations
    exact Set.union_subset (Set.union_subset h (Set.subset_union_right.trans h))
      (Set.empty_subset _)
  | cons s Λ ih =>
    intro Γ Δ values ambient body h
    have head := Declaration.derivation_existsIntroAlong_supported U
      (Renaming.append (fun i => values (.there i)) ambient) (values .here) body h
    have tailBody :=
      (Declaration.formulaSupport_conclusion_subset_derivation
        (existsIntroAlong (T := P.theory)
          (Renaming.append (fun i => values (.there i)) ambient) (values .here) body)).trans head
    exact (Declaration.derivation_cut_subset _ _).trans
      (Set.union_subset head (ih (fun i => values (.there i)) ambient body.ex tailBody))

/-- Graph-to-definedness uses only the original instantiated value graph. -/
theorem graphAtDefined_supported {P : PrimitivePresentation.{u}}
    {Γ Δ : List P.signature.SortType} {s : P.signature.SortType}
    (U : DeclarationContext P) (t : Term P.signature Γ s)
    (ambient : Renaming Γ Δ) (y : Var Δ s)
    (h : Declaration.formulaSupport (t.graphAt ambient y) ⊆ U.declarations) :
    Declaration.derivation (graphAtDefined (T := P.theory) t ambient y) ⊆ U.declarations := by
  have same : t.graph.rename (Renaming.cons y ambient) = t.graphAt ambient y :=
    (Term.graphAt_eq_rename_graph t ambient y).symm
  let a := existsIntroAlong (T := P.theory) ambient y t.graph
  have ha : Declaration.derivation a ⊆ U.declarations := by
    apply Declaration.derivation_existsIntroAlong_supported U ambient y t.graph
    rw [same]
    exact h
  have tree : graphAtDefined (T := P.theory) t ambient y =
      cast (congrArg (fun p => Derivation P.theory p (t.defined.rename ambient)) same) a := rfl
  rw [tree, Declaration.derivation_cast_input same]
  exact ha

/-- Reconstruct the original application graph at already derived argument values. -/
def applicationGraphOfValues (op : Operation T.signature)
    (args : ∀ {s}, Var op.arity.inputs s → Term T.signature Γ s)
    (ambient : Renaming Γ Δ) (values : Renaming op.arity.inputs Δ)
    (guard : Formula T.signature Δ)
    (value : ∀ {s} (i : Var op.arity.inputs s),
      Derivation T guard ((args i).graphAt ambient (values i)))
    (y : Var Δ op.arity.output) :
    Derivation T (guard.conj (.atom (.graph op values y)))
      ((Term.app op args).graphAt ambient y) := by
  let body : Formula T.signature (op.arity.inputs ++ Δ) :=
    (Formula.conjoin op.arity.inputs fun i => (args i).graphAt
      (Renaming.comp (Var.shift op.arity.inputs) ambient) (i.inLeft Δ)).conj
        (.atom (.graph op (Var.inLeft Δ) (y.shift op.arity.inputs)))
  have filledAmbient :
      @Renaming.comp T.signature.SortType Γ (op.arity.inputs ++ Δ) Δ
        (Renaming.append values (fun i => i))
        (Renaming.comp (Var.shift op.arity.inputs) ambient) = @ambient := by
    funext s i
    exact Renaming.append_id_shift values (ambient i)
  have filled : Derivation T (guard.conj (.atom (.graph op values y)))
      (body.rename (Renaming.append values (fun i => i))) := by
    simp only [body, Formula.rename_conj, Formula.rename_conjoin, Term.graphAt_rename,
      filledAmbient, Renaming.append_id_shift, Renaming.append_inLeft,
      Formula.rename_atom, Atomic.rename_graph]
    exact .andIntro (conjoinIntro _ (fun i => .cut (.andLeft _ _) (value i))) (.andRight _ _)
  have pack := existsManyIntroAlongDirect (T := T) values (fun i => i) body
  simpa only [Term.graphAt_app, Formula.rename_id] using Derivation.cut filled pack

/-- The original application graph tree uses only its guard, the actual
operation declaration and the already supplied argument-value trees. -/
theorem applicationGraphOfValues_supported {P : PrimitivePresentation.{u}}
    {Γ Δ : List P.signature.SortType} (U : DeclarationContext P)
    (op : Operation P.signature)
    (args : ∀ {s}, Var op.arity.inputs s → Term P.signature Γ s)
    (ambient : Renaming Γ Δ) (values : Renaming op.arity.inputs Δ)
    (guard : Formula P.signature Δ)
    (value : ∀ {s} (i : Var op.arity.inputs s),
      Derivation P.theory guard ((args i).graphAt ambient (values i)))
    (y : Var Δ op.arity.output)
    (hg : Declaration.formulaSupport guard ⊆ U.declarations)
    (hop : Declaration.ofOperation op ∈ U.declarations)
    (hv : ∀ {s} (i : Var op.arity.inputs s),
      Declaration.derivation (value i) ⊆ U.declarations) :
    Declaration.derivation
      (applicationGraphOfValues (T := P.theory) op args ambient values guard value y) ⊆
        U.declarations := by
  let atom : Formula P.signature Δ := .atom (.graph op values y)
  let components : ∀ {s}, Var op.arity.inputs s → Formula P.signature Δ :=
    fun i => (args i).graphAt ambient (values i)
  let body : Formula P.signature (op.arity.inputs ++ Δ) :=
    (Formula.conjoin op.arity.inputs fun i => (args i).graphAt
      (Renaming.comp (Var.shift op.arity.inputs) ambient) (i.inLeft Δ)).conj
        (.atom (.graph op (Var.inLeft Δ) (y.shift op.arity.inputs)))
  have filledAmbient :
      @Renaming.comp P.signature.SortType Γ (op.arity.inputs ++ Δ) Δ
        (Renaming.append values (fun i => i))
        (Renaming.comp (Var.shift op.arity.inputs) ambient) = @ambient := by
    funext s i
    exact Renaming.append_id_shift values (ambient i)
  have filledBody : body.rename (Renaming.append values (fun i => i)) =
      (Formula.conjoin op.arity.inputs components).conj atom := by
    simp only [body, components, atom, Formula.rename_conj, Formula.rename_conjoin,
      Term.graphAt_rename, filledAmbient, Renaming.append_id_shift, Renaming.append_inLeft,
      Formula.rename_atom, Atomic.rename_graph]
  let raw : Derivation P.theory (guard.conj atom)
      ((Formula.conjoin op.arity.inputs components).conj atom) :=
    .andIntro
      (conjoinIntro (T := P.theory) (p := guard.conj atom) (Λ := op.arity.inputs)
        (fun {s} (i : Var op.arity.inputs s) => components i)
        (fun {s} (i : Var op.arity.inputs s) =>
          Derivation.cut (Derivation.andLeft (T := P.theory) guard atom) (value i)))
      (Derivation.andRight (T := P.theory) guard atom)
  let filled : Derivation P.theory (guard.conj atom)
      (body.rename (Renaming.append values (fun i => i))) :=
    cast (congrArg (fun q => Derivation P.theory (guard.conj atom) q) filledBody.symm) raw
  have result : (Formula.existsMany op.arity.inputs body).rename (fun i => i) =
      (Term.app op args).graphAt ambient y := by
    rw [Formula.rename_id, Term.graphAt_app]
    rfl
  have tree : applicationGraphOfValues (T := P.theory) op args ambient values guard value y =
      cast (congrArg (fun q => Derivation P.theory (guard.conj atom) q) result)
        (Derivation.cut filled
          (existsManyIntroAlongDirect (T := P.theory) values (fun i => i) body)) := rfl
  have ha : Declaration.formula atom ⊆ U.declarations := Set.singleton_subset_iff.mpr hop
  have hguard : Declaration.formula guard ⊆ U.declarations := Set.subset_union_right.trans hg
  have hsource : Declaration.formulaSupport (guard.conj atom) ⊆ U.declarations :=
    Set.union_subset ((Declaration.sorts_subset_formulaSupport guard).trans hg)
      (Set.union_subset hguard ha)
  have hleft : Declaration.derivation (Derivation.andLeft (T := P.theory) guard atom) ⊆
      U.declarations := by
    change ((Declaration.sorts Δ ∪ (Declaration.formula guard ∪ Declaration.formula atom)) ∪
      Declaration.formula guard) ∪ ∅ ⊆ U.declarations
    exact Set.union_subset (Set.union_subset hsource hguard) (Set.empty_subset _)
  have hright : Declaration.derivation (Derivation.andRight (T := P.theory) guard atom) ⊆
      U.declarations := by
    change ((Declaration.sorts Δ ∪ (Declaration.formula guard ∪ Declaration.formula atom)) ∪
      Declaration.formula atom) ∪ ∅ ⊆ U.declarations
    exact Set.union_subset (Set.union_subset hsource ha) (Set.empty_subset _)
  have hraw : Declaration.derivation raw ⊆ U.declarations :=
    (Declaration.derivation_andIntro_subset _ _).trans (Set.union_subset
      (Declaration.derivation_conjoinIntro_subset hsource op.arity.inputs components _
        (fun i => (Declaration.derivation_cut_subset _ _).trans
          (Set.union_subset hleft (hv i)))) hright)
  have hfilled : Declaration.derivation filled ⊆ U.declarations := by
    dsimp only [filled]
    rw [Declaration.derivation_cast_output filledBody.symm]
    exact hraw
  have hpack := existsManyIntroAlongDirect_supported U values (fun i => i) body
    ((Declaration.formulaSupport_conclusion_subset_derivation filled).trans hfilled)
  rw [tree, Declaration.derivation_cast_output result]
  exact (Declaration.derivation_cut_subset _ _).trans (Set.union_subset hfilled hpack)

/-- A common witnessed output introduces equality of the two original terms. -/
private def equalityOfGraphs {s : T.signature.SortType} (a b : Term T.signature Γ s)
    (ambient : Renaming Γ Δ) (y : Var Δ s) :
    Derivation T ((a.graphAt ambient y).conj (b.graphAt ambient y))
      ((Formula.termEq a b).rename ambient) := by
  simpa only [Formula.termEq_eq_ex, Formula.rename_conj, ← Term.graphAt_eq_rename_graph] using
    (existsIntroAlong (T := T) ambient y (a.graph.conj b.graph))

/-- A total primitive or quantity has a graph output at any typed input variables. -/
private def primitiveOutput [IsEmpty T.signature.Partial]
    (op : Operation T.signature) (inputs : Renaming op.arity.inputs Γ) :
    Derivation T .truth
      (.ex (.atom (.graph op (fun i => .there (inputs i)) .here))) := by
  cases op with
  | total f =>
    have h := (Derivation.graph (T := T) (.totality f)).rename inputs
    simpa only [GraphAxiom.toLaw_totality, GraphAxiom.hasOutput_eq_ex_graph,
      Formula.rename_truth, Formula.rename_ex, Formula.rename_atom, Atomic.rename_graph,
      Renaming.lift_here, Renaming.lift_there] using h
  | quantity q =>
    have h := (Derivation.graph (T := T) (.quantityTotality q)).rename inputs
    simpa only [GraphAxiom.toLaw_quantityTotality, GraphAxiom.hasOutput_eq_ex_graph,
      Formula.rename_truth, Formula.rename_ex, Formula.rename_atom, Atomic.rename_graph,
      Renaming.lift_here, Renaming.lift_there] using h
  | partialOp p => exact False.elim (isEmptyElim p : False)

/-- Given total arguments, primitive graph totality derives totality of the actual application. -/
private def applicationDefined [IsEmpty T.signature.Partial] (op : Operation T.signature)
    (args : ∀ {s}, Var op.arity.inputs s → Term T.signature Γ s)
    (total : ∀ {s} (i : Var op.arity.inputs s), Derivation T .truth (args i).defined) :
    Derivation T .truth (Term.app op args).defined := by
  let Λ := op.arity.inputs
  let ambient : Renaming Γ (Λ ++ Γ) := Var.shift Λ
  let values : Renaming Λ (Λ ++ Γ) := Var.inLeft Γ
  let graphs := Formula.witnessConjunction Λ (fun i => (args i).graph)
  have valuesAt {s : T.signature.SortType} (i : Var Λ s) :
      Derivation T graphs ((args i).graphAt ambient (values i)) := by
    simpa only [graphs, Formula.witnessConjunction_eq_conjoin, Term.graphAt_eq_rename_graph]
      using (conjoinAt (T := T) (fun i => ((args i).graph).rename
        (Renaming.cons (i.inLeft Γ) (Var.shift Λ))) i)
  let old : Renaming Γ (op.arity.output :: (Λ ++ Γ)) := fun i => .there (ambient i)
  let bound : Renaming Λ (op.arity.output :: (Λ ++ Γ)) := fun i => .there (values i)
  let guard := graphs.rename (fun i => Var.there (t := op.arity.output) i)
  have liftedValues {s : T.signature.SortType} (i : Var Λ s) :
      Derivation T guard ((args i).graphAt old (bound i)) := by
    simpa only [guard, old, bound, Term.graphAt_rename, Renaming.comp_apply] using
      (valuesAt i).rename (fun i => Var.there (t := op.arity.output) i)
  have graph := applicationGraphOfValues op args old bound guard liftedValues .here
  have inside := Derivation.cut graph (graphAtDefined (Term.app op args) old .here)
  have inside' : Derivation T
      (guard.conj (.atom (.graph op bound .here)))
      (((Term.app op args).defined.rename ambient).rename (fun i => Var.there i)) := by
    simpa only [Formula.rename_comp, old, Renaming.comp_apply] using inside
  have fromGraphs : Derivation T graphs ((Term.app op args).defined.rename ambient) :=
    .cut (.andIntro (.refl _) (.cut (.truth _) (primitiveOutput op values))) (.existsElim inside')
  have witnesses : Derivation T .truth (Formula.existsMany Λ graphs) :=
    .cut (conjoinIntro _ total) (packExistences (fun i => (args i).graph))
  exact .cut witnesses (existsManyElim fromGraphs)

/-- The original initializer and body totality trees derive totality of strict binding. -/
private def letBindDefined {s t : T.signature.SortType}
    (init : Term T.signature Γ s) (body : Term T.signature (s :: Γ) t)
    (hi : Derivation T .truth init.defined) (hb : Derivation T .truth body.defined) :
    Derivation T .truth (Term.letBind init body).defined := by
  let term := Term.letBind init body
  let ambient : Renaming Γ (t :: s :: Γ) := fun i => .there (.there i)
  let node : Formula T.signature (s :: t :: s :: Γ) :=
    (init.graphAt (fun i => .there (ambient i)) .here).conj
      (body.graphAt (Renaming.lift ambient) (.there .here))
  have filled : node.rename (Renaming.openHead (.there .here)) =
      (init.graph.rename (fun i => .there i)).conj body.graph := by
    simp only [node, Formula.rename_conj, Term.graphAt_rename, Renaming.comp_lift,
      Renaming.openHead_here, Renaming.openHead_there, Term.graph_eq_graphAt]
    apply congrArg₂ Formula.conj
    · rfl
    · congr 1
      funext a i
      cases i <;> rfl
  have pack : Derivation T ((init.graph.rename (fun i => .there i)).conj body.graph)
      (term.graphAt ambient .here) := by
    change Derivation T _ node.ex
    rw [← filled]
    exact .existsIntro node (.there .here)
  have inside : Derivation T ((init.graph.rename (fun i => .there i)).conj body.graph)
      (((term.defined).rename (fun i => Var.there (t := s) i)).rename
        (fun i => Var.there (t := t) i)) := by
    have defined := Derivation.cut pack (graphAtDefined term ambient .here)
    simpa only [Formula.rename_comp, ambient, Renaming.comp_apply] using defined
  have atInit : Derivation T init.graph (term.defined.rename (fun i => Var.there i)) :=
    .cut (.andIntro (.refl _) (.cut (.truth _) hb)) (.existsElim inside)
  exact .cut hi (existsElimPlain atInit)

/-- Every original Part I term without partial primitives has a written
totality derivation from graph rules alone, including strict `letBind`. -/
def totalTermDefined [IsEmpty T.signature.Partial]
    {s : T.signature.SortType} (t : Term T.signature Γ s) :
    Derivation T .truth t.defined := by
  induction t with
  | var i => exact .cut (.eqRefl i) (.existsIntro (Term.var i).graph i)
  | app op args ih => exact applicationDefined op args ih
  | letBind init body hi hb => exact letBindDefined init body hi hb

/-- Pointwise equal argument terms give equal applications, using the same
actual common value witnesses and a structural primitive-totality tree. -/
def totalApplicationTermEqCongr [IsEmpty T.signature.Partial] (op : Operation T.signature)
    (left right : ∀ {s}, Var op.arity.inputs s → Term T.signature Γ s)
    (equal : ∀ {s} (i : Var op.arity.inputs s),
      Derivation T .truth (Formula.termEq (left i) (right i))) :
    Derivation T .truth (Formula.termEq (Term.app op left) (Term.app op right)) := by
  let Λ := op.arity.inputs
  let ambient : Renaming Γ (Λ ++ Γ) := Var.shift Λ
  let values : Renaming Λ (Λ ++ Γ) := Var.inLeft Γ
  let condition : ∀ {s}, Var Λ s → Formula T.signature (s :: Γ) :=
    fun i => (left i).graph.conj (right i).graph
  let graphs := Formula.witnessConjunction Λ condition
  have pairValues {s : T.signature.SortType} (i : Var Λ s) : Derivation T graphs
      (((left i).graphAt ambient (values i)).conj ((right i).graphAt ambient (values i))) := by
    simpa only [graphs, Formula.witnessConjunction_eq_conjoin, Formula.rename_conj,
      Term.graphAt_eq_rename_graph] using (conjoinAt (T := T)
        (fun i => ((left i).graph.conj (right i).graph).rename
          (Renaming.cons (i.inLeft Γ) (Var.shift Λ))) i)
  let old : Renaming Γ (op.arity.output :: (Λ ++ Γ)) := fun i => .there (ambient i)
  let bound : Renaming Λ (op.arity.output :: (Λ ++ Γ)) := fun i => .there (values i)
  let guard := graphs.rename (fun i => Var.there (t := op.arity.output) i)
  have liftedLeft {s : T.signature.SortType} (i : Var Λ s) :
      Derivation T guard ((left i).graphAt old (bound i)) := by
    simpa only [guard, old, bound, Term.graphAt_rename, Renaming.comp_apply] using
      (Derivation.cut (pairValues i) (.andLeft _ _)).rename (fun i => Var.there (t := op.arity.output) i)
  have liftedRight {s : T.signature.SortType} (i : Var Λ s) :
      Derivation T guard ((right i).graphAt old (bound i)) := by
    simpa only [guard, old, bound, Term.graphAt_rename, Renaming.comp_apply] using
      (Derivation.cut (pairValues i) (.andRight _ _)).rename (fun i => Var.there (t := op.arity.output) i)
  have leftGraph := applicationGraphOfValues op left old bound guard liftedLeft .here
  have rightGraph := applicationGraphOfValues op right old bound guard liftedRight .here
  have inside := Derivation.cut (.andIntro leftGraph rightGraph)
    (equalityOfGraphs (Term.app op left) (Term.app op right) old .here)
  have inside' : Derivation T (guard.conj (.atom (.graph op bound .here)))
      (((Formula.termEq (Term.app op left) (Term.app op right)).rename ambient).rename
        (fun i => Var.there i)) := by
    simpa only [Formula.rename_comp, old, Renaming.comp_apply] using inside
  have fromGraphs : Derivation T graphs
      ((Formula.termEq (Term.app op left) (Term.app op right)).rename ambient) :=
    .cut (.andIntro (.refl _) (.cut (.truth _) (primitiveOutput op values))) (.existsElim inside')
  have witnesses : Derivation T .truth (Formula.existsMany Λ graphs) :=
    .cut (conjoinIntro _ equal) (packExistences condition)
  exact .cut witnesses (existsManyElim fromGraphs)

/-- Quantity application preserves an already written equality derivation at
every actual typed argument, retaining the original required-Law leaves. -/
def quantityTermEqCongr [IsEmpty T.signature.Partial] (q : T.signature.Quantity)
    (left right : ∀ {s}, Var (T.signature.quantityArity q).inputs s → Term T.signature Γ s)
    (equal : ∀ {s} (i : Var (T.signature.quantityArity q).inputs s),
      Derivation T .truth (Formula.termEq (left i) (right i))) :
    Derivation T .truth
      (Formula.termEq (Term.app (.quantity q) left) (Term.app (.quantity q) right)) :=
  totalApplicationTermEqCongr (.quantity q) left right equal

end SHIGURE.Derivation
