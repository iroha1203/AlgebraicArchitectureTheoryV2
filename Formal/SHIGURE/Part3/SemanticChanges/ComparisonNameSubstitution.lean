import Formal.SHIGURE.Part3.SemanticChanges.SelectedSyntaxNames
import Formal.SHIGURE.Part1.Substitution

/-!
# Declaration names and simultaneous substitution

Each argument is read at its original position even when two distinct
sorts receive the same name.
-/

universe u

namespace SHIGURE.SignatureNames

variable {S T : Signature.{u}} (n : SignatureNames S T)
variable {Γ Δ : List S.SortType} {s : S.SortType}

/-- Name every replacement term at its original input position. -/
def mapSub (θ : Substitution S Γ Δ) : Substitution T (Γ.map n.onSort) (Δ.map n.onSort) :=
  ⟨Var.reindex n.onSort (fun i => n.term (θ i))⟩

/-- At the image of a position the named replacement is the image of its term. -/
theorem mapSub_apply (θ : Substitution S Γ Δ) (i : Var Γ s) :
    n.mapSub θ (i.mapSorts n.onSort) = n.term (θ i) :=
  Var.reindex_mapSorts _ _ _

/-- An application has the declared arity after its name and arguments are changed. -/
theorem term_namedApp (op : Operation S) (args : ∀ {a}, Var op.arity.inputs a → Term S Γ a) :
    n.term (.app op args) = Term.reindexedApp (n.operation op) (n.operationArity op).symm
      (Var.reindex n.onSort (fun i => n.term (args i))) := rfl

/-- Renaming the free positions passes through the arity transport of an application. -/
private theorem renameApp {A : Signature.{u}} {G D : List A.SortType} (op : Operation A)
    {arity : Arity A.SortType} (h : op.arity = arity)
    (xs : ∀ {a}, Var arity.inputs a → Term A G a) (ρ : Renaming G D) :
    (Term.reindexedApp op h xs).rename ρ = Term.reindexedApp op h (fun i => (xs i).rename ρ) := by
  cases h
  rfl

/-- Substitution in an application substitutes into each typed argument. -/
private theorem substituteApp {A : Signature.{u}} {G D : List A.SortType} (op : Operation A)
    {arity : Arity A.SortType} (h : op.arity = arity)
    (xs : ∀ {a}, Var arity.inputs a → Term A G a) (θ : Substitution A G D) :
    (Term.reindexedApp op h xs).substitute θ = Term.reindexedApp op h (fun i => (xs i).substitute θ) := by
  cases h
  rfl

/-- Equality on original argument positions determines the whole named argument family. -/
private theorem extPositions {A B : Type u} {G : List A} (f : A → B) {C : B → Type u}
    {x y : ∀ {a}, Var (G.map f) a → C a}
    (onImage : ∀ {a} (i : Var G a), x (i.mapSorts f) = y (i.mapSorts f)) : @x = @y := by
  funext a j
  exact Var.forall_mapSorts f (P := fun i => x i = y i) onImage j

/-- Changing declaration names commutes with renaming the free variables of a term. -/
theorem term_rename (ρ : Renaming Γ Δ) (t : Term S Γ s) :
    n.term (t.rename ρ) = (n.term t).rename (ρ.mapSorts n.onSort) := by
  induction t generalizing Δ with
  | var i => exact congrArg Term.var (Renaming.mapSorts_apply _ _ _).symm
  | app op xs ih =>
    rw [Term.rename_app, term_namedApp, term_namedApp, renameApp]
    congr 1
    apply extPositions n.onSort
    intro a i
    simpa only [Var.reindex_mapSorts] using ih i ρ
  | letBind x b hx hb =>
    change Term.letBind (n.term (x.rename ρ)) (n.term (b.rename (Renaming.lift ρ))) = _
    rw [hx, hb, Renaming.mapSorts_lift]
    rfl

/-- The named lifted substitution keeps the binder and weakens all earlier positions. -/
theorem mapSub_lift (θ : Substitution S Γ Δ) :
    n.mapSub (θ.lift (s := s)) = (n.mapSub θ).lift := by
  apply Substitution.ext
  intro b j
  refine Var.forall_mapSorts n.onSort (P := fun i => (n.mapSub (θ.lift (s := s))) i = (n.mapSub θ).lift i) ?_ j
  intro a i
  cases i with
  | here => rw [mapSub_apply]; rfl
  | there i =>
    rw [mapSub_apply, Var.mapSorts_there, Substitution.lift_there, Substitution.lift_there,
      mapSub_apply, term_rename, Renaming.mapSorts_there]

/-- Naming a substituted term agrees literally with substituting its named replacements. -/
theorem term_substitute (θ : Substitution S Γ Δ) (t : Term S Γ s) :
    n.term (t.substitute θ) = (n.term t).substitute (n.mapSub θ) := by
  induction t generalizing Δ with
  | var i => exact (mapSub_apply n θ i).symm
  | app op xs ih =>
    rw [Term.substitute_app, term_namedApp, term_namedApp, substituteApp]
    congr 1
    apply extPositions n.onSort
    intro a i
    simpa only [Var.reindex_mapSorts] using ih i θ
  | letBind x b hx hb =>
    change Term.letBind (n.term (x.substitute θ)) (n.term (b.substitute θ.lift)) = _
    rw [hx, hb, mapSub_lift]
    rfl

/-- Naming preserves the order and multiplicity of conjuncts in an indexed conjunction. -/
theorem formula_conjoin (Λ : List S.SortType) (p : ∀ {a}, Var Λ a → Formula S Γ) :
    n.formula (Formula.conjoin Λ p) = Formula.conjoin (Λ.map n.onSort)
      (Var.reindex n.onSort (C := fun _ => Formula T (Γ.map n.onSort)) (fun i => n.formula (p i))) := by
  induction Λ with
  | nil => simp only [Formula.conjoin_nil, formula_truth, List.map_nil]
  | cons s Λ ih =>
    simp only [Formula.conjoin_cons, formula_conj, List.map_cons, Var.reindex_here, Var.reindex_there, ih]

/-- Naming a block of witnesses preserves all binders and their positions. -/
theorem formula_existsMany (Λ : List S.SortType) (p : Formula S (Λ ++ Γ)) :
    n.formula (Formula.existsMany Λ p) =
      Formula.existsMany (Λ.map n.onSort) ((n.formula p).rename (Renaming.mapAppend n.onSort Λ)) := by
  induction Λ with
  | nil => simp only [Formula.existsMany_nil, List.map_nil, Renaming.mapAppend_nil, Formula.rename_id]
  | cons s Λ ih =>
    simp only [Formula.existsMany_cons, ih, formula_ex, Formula.rename_ex, List.map_cons, Renaming.mapAppend_cons]

/-- Record a primitive graph at the common arity of its original and renamed declarations. -/
private def atGraph {A : Signature.{u}} {G : List A.SortType} (op : Operation A)
    {a : Arity A.SortType} (h : a = op.arity) (r : Renaming a.inputs G) (y : Var G a.output) : Atomic A G :=
  .graph op (congrArg Arity.inputs h ▸ r) (congrArg Arity.output h ▸ y)

/-- A graph at an identified arity retains that identification under a position map. -/
private theorem renameAtGraph {A : Signature.{u}} {G D : List A.SortType} (op : Operation A)
    {a : Arity A.SortType} (h : a = op.arity) (r : Renaming a.inputs G) (y : Var G a.output)
    (ρ : Renaming G D) :
    (atGraph op h r y).rename ρ = atGraph op h (Renaming.comp ρ r) (ρ y) := by
  cases h
  rfl

/-- Naming the graph atom sends both its argument map and its output along the same sort map. -/
private theorem namedGraph (op : Operation S) (ρ : Renaming op.arity.inputs Γ) (y : Var Γ op.arity.output) :
    n.formula (.atom (.graph op ρ y)) =
      .atom (atGraph (n.operation op) (n.operationArity op) (ρ.mapSorts n.onSort) (y.mapSorts n.onSort)) := rfl

/-- The graph of an application at an identified arity binds the arguments at that arity. -/
private theorem graphAtApp {A : Signature.{u}} {G D : List A.SortType} (op : Operation A)
    {a : Arity A.SortType} (h : a = op.arity) (xs : ∀ {b}, Var a.inputs b → Term A G b)
    (ρ : Renaming G D) (y : Var D a.output) :
    (Term.reindexedApp op h.symm xs).graphAt ρ y = Formula.existsMany a.inputs
      ((Formula.conjoin a.inputs fun i => (xs i).graphAt (Renaming.comp (Var.shift a.inputs) ρ)
        (i.inLeft D)).conj (.atom (atGraph op h (Var.inLeft D) (y.shift a.inputs)))) := by
  cases h
  rfl

/-- Naming a value graph commutes with its free-variable map and its output position. -/
theorem formula_graphAt (t : Term S Γ s) (ρ : Renaming Γ Δ) (y : Var Δ s) :
    n.formula (t.graphAt ρ y) = (n.term t).graphAt (ρ.mapSorts n.onSort) (y.mapSorts n.onSort) := by
  induction t generalizing Δ with
  | var i =>
    exact congrArg (fun j => Formula.atom (.eq j (y.mapSorts n.onSort)))
      (Renaming.mapSorts_apply _ _ _).symm
  | @app G op xs ih =>
    rw [Term.graphAt_app, term_namedApp, graphAtApp _ (n.operationArity op), formula_existsMany, formula_conj,
      Formula.rename_conj, formula_conjoin, Formula.rename_conjoin, namedGraph, Formula.rename_atom,
      renameAtGraph, Renaming.mapAppend_comp_mapSorts_inLeft, Renaming.mapAppend_shift]
    congr 3
    apply extPositions n.onSort
    intro a j
    simp only [Var.reindex_mapSorts]
    rw [ih, Term.graphAt_rename, Renaming.mapAppend_inLeft]
    exact congrArg (fun r => ((n.term (xs j)).graphAt r ((j.mapSorts n.onSort).inLeft _)))
      (Renaming.mapAppend_comp_mapSorts_shift n.onSort op.arity.inputs ρ)
  | @letBind G b a x body hx hb =>
    have shift : @Renaming.mapSorts _ _ G (b :: Δ) n.onSort (fun i => Var.there (ρ i)) =
        (fun {_} i => Var.there (t := n.onSort b) ((ρ.mapSorts n.onSort) i)) := by
      apply Renaming.ext_mapSorts n.onSort
      intro t i
      simp only [Renaming.mapSorts_apply]
      rfl
    change n.formula ((x.graphAt _ .here).conj (body.graphAt _ (.there y))).ex = _
    rw [formula_ex, formula_conj, hx, hb, shift, Renaming.mapSorts_lift]
    rfl

/-- Naming equality of partial terms preserves both written value graphs. -/
theorem formula_termEq (x y : Term S Γ s) :
    n.formula (Formula.termEq x y) = Formula.termEq (n.term x) (n.term y) := by
  simp only [Formula.termEq, formula_ex, formula_conj, Term.graph_eq_graphAt,
    formula_graphAt, Renaming.mapSorts_there, Var.mapSorts_here]

/-- Binding all arguments commutes with naming the argument terms and the body. -/
theorem formula_bindArguments (Λ : List S.SortType) (xs : ∀ {a}, Var Λ a → Term S Γ a)
    (p : Formula S (Λ ++ Γ)) :
    n.formula (Formula.bindArguments Λ xs p) = Formula.bindArguments (Λ.map n.onSort)
      (Var.reindex n.onSort (fun i => n.term (xs i))) ((n.formula p).rename (Renaming.mapAppend n.onSort Λ)) := by
  rw [Formula.bindArguments_eq_existsMany, Formula.bindArguments_eq_existsMany,
    formula_existsMany, formula_conj, Formula.rename_conj, formula_conjoin, Formula.rename_conjoin]
  apply congrArg (Formula.existsMany _)
  apply congrArg (fun q => Formula.conj q _)
  apply congrArg (fun (a : ∀ {t}, Var (Λ.map n.onSort) t → Formula T _) => Formula.conjoin _ a)
  apply extPositions n.onSort
  intro t i
  simp only [Var.reindex_mapSorts, formula_graphAt, Term.graphAt_rename, Renaming.mapAppend_inLeft]
  congr 1
  apply Renaming.ext_mapSorts n.onSort
  intro b j
  simp only [Renaming.comp_apply, Renaming.mapSorts_apply, Renaming.mapAppend_shift]

/-- Naming preserves context transport in a formula. -/
theorem formula_castContext {G : List S.SortType} (h : Γ = G) (p : Formula S Γ) :
    n.formula (p.castContext h) = (n.formula p).castContext (congrArg (List.map n.onSort) h) := by
  cases h
  rfl

/-- Naming preserves context transport in a term. -/
theorem term_castContext {G : List S.SortType} (h : Γ = G) (x : Term S Γ s) :
    n.term (x.castContext h) = (n.term x).castContext (congrArg (List.map n.onSort) h) := by
  cases h
  rfl

/-- Naming the sort transport of a term transports its named result. -/
theorem term_castSort {t : S.SortType} (h : s = t) (x : Term S Γ s) :
    n.term (cast (congrArg (Term S Γ) h) x) =
      cast (congrArg (Term T (Γ.map n.onSort)) (congrArg n.onSort h)) (n.term x) := by
  cases h
  rfl

/-- Rewriting the input list of a rel transports exactly its bound tuple. -/
private theorem boundRel {A : Signature.{u}} {G D Λ : List A.SortType} (r : A.Rel)
    (h : Λ = A.relInputs r) (xs : ∀ {a}, Var Λ a → Term A G a)
    (r₀ : Renaming Λ D) (k : Renaming D (Λ ++ G))
    (hk : @Renaming.comp _ Λ D (Λ ++ G) k r₀ = (fun {_} i => i.inLeft G)) :
    Formula.bindArguments Λ xs ((Formula.atom (Atomic.rel r (h ▸ r₀))).rename k) =
      Formula.termRel r (h ▸ xs) := by
  cases h
  change Formula.bindArguments _ xs (.atom (.rel r (Renaming.comp k r₀))) =
      Formula.termRel r xs
  rw [hk]
  rfl

/-- The named rel expansion binds each renamed argument once, at its original position. -/
theorem formula_termRel (r : S.Rel)
    (xs : ∀ {a}, Var (S.relInputs r) a → Term S Γ a) :
    n.formula (Formula.termRel r xs) = Formula.termRel (n.onRel r)
      ((n.relInputs r) ▸ (Var.reindex n.onSort (fun i => n.term (xs i)))) := by
  rw [Formula.termRel_eq_bindArguments, formula_bindArguments]
  exact boundRel _ _ _ _ _ (Renaming.mapAppend_comp_mapSorts_inLeft n.onSort _)

/-- Rewriting the input list of a domain transports exactly its bound tuple. -/
private theorem boundDomain {A : Signature.{u}} {G D Λ : List A.SortType} (p : A.Partial)
    (h : Λ = (A.partialArity p).inputs) (xs : ∀ {a}, Var Λ a → Term A G a)
    (r₀ : Renaming Λ D) (k : Renaming D (Λ ++ G))
    (hk : @Renaming.comp _ Λ D (Λ ++ G) k r₀ = (fun {_} i => i.inLeft G)) :
    Formula.bindArguments Λ xs ((Formula.atom (Atomic.domain p (h ▸ r₀))).rename k) =
      Formula.termDomain p (h ▸ xs) := by
  cases h
  change Formula.bindArguments _ xs (.atom (.domain p (Renaming.comp k r₀))) =
      Formula.termDomain p xs
  rw [hk]
  rfl

/-- The named domain expansion binds each renamed argument once, at its original position. -/
theorem formula_termDomain (p : S.Partial)
    (xs : ∀ {a}, Var ((S.partialArity p).inputs) a → Term S Γ a) :
    n.formula (Formula.termDomain p xs) = Formula.termDomain (n.onPartial p)
      ((congrArg Arity.inputs (n.partialArity p)) ▸ (Var.reindex n.onSort (fun i => n.term (xs i)))) := by
  rw [Formula.termDomain_eq_bindArguments, formula_bindArguments]
  exact boundDomain _ _ _ _ _ (Renaming.mapAppend_comp_mapSorts_inLeft n.onSort _)

/-- The named tuple with a distinguished output retains that output at the head. -/
private theorem reindexCons {Λ : List S.SortType} (xs : ∀ {a}, Var Λ a → Term S Γ a)
    (y : Term S Γ s) :
    @Var.reindex _ _ n.onSort (fun a => Term T (Γ.map n.onSort) a) (s :: Λ)
      (fun i => n.term (Term.argsCons y xs i)) =
      @Term.argsCons T (Γ.map n.onSort) (n.onSort s) (Λ.map n.onSort)
        (n.term y) (Var.reindex n.onSort (fun i => n.term (xs i))) := by
  funext t i
  cases i with
  | here => rfl
  | there i => rfl

/-- Transporting the operation arity preserves its expanded term graph. -/
private theorem boundGraph {A : Signature.{u}} {G D : List A.SortType} (op : Operation A)
    {a : Arity A.SortType} (h : a = op.arity) (xs : ∀ {b}, Var a.inputs b → Term A G b)
    (y : Term A G a.output) (r : Renaming a.inputs D) (z : Var D a.output)
    (k : Renaming D ((a.output :: a.inputs) ++ G))
    (hr : @Renaming.comp _ a.inputs D _ k r = (fun {_} i => (Var.there i).inLeft G))
    (hz : k z = (Var.here : Var (a.output :: a.inputs) a.output).inLeft G) :
    Formula.bindArguments (a.output :: a.inputs) (Term.argsCons y xs)
      ((Formula.atom (atGraph op h r z)).rename k) =
      Formula.termGraph op (congrArg Arity.inputs h ▸ xs) (congrArg Arity.output h ▸ y) := by
  cases h
  rw [Formula.rename_atom, renameAtGraph, hr, hz]
  rfl

/-- Naming an operation graph preserves the output binder and every argument binder. -/
theorem formula_termGraph (op : Operation S)
    (xs : ∀ {a}, Var op.arity.inputs a → Term S Γ a) (y : Term S Γ op.arity.output) :
    n.formula (Formula.termGraph op xs y) = Formula.termGraph (n.operation op)
      (congrArg Arity.inputs (n.operationArity op) ▸ (Var.reindex n.onSort (fun i => n.term (xs i))))
      (congrArg Arity.output (n.operationArity op) ▸ n.term y) := by
  rw [Formula.termGraph_eq_bindArguments, formula_bindArguments, reindexCons, namedGraph]
  apply boundGraph (n.operation op) (n.operationArity op)
  · apply Renaming.ext_mapSorts n.onSort
    intro t i
    simp only [Renaming.comp_apply, Renaming.mapSorts_apply, Renaming.mapAppend_inLeft, Var.mapSorts_there]
  · exact Renaming.mapAppend_inLeft n.onSort Var.here

/-- Substitution into the images of argument positions yields the named replacement tuple. -/
private theorem subArgs {Λ : List S.SortType} {Λ' : List T.SortType} (h : Λ.map n.onSort = Λ')
    (θ : Substitution S Γ Δ) (r : Renaming Λ Γ) :
    (fun {a} => h ▸ (@Var.reindex _ _ n.onSort (fun t => Term T (Δ.map n.onSort) t) Λ
      (fun i => n.term (θ (r i))) a)) =
      (fun {a} (i : Var Λ' a) => n.mapSub θ ((h ▸ r.mapSorts n.onSort : Renaming Λ' _) i)) := by
  cases h
  apply extPositions n.onSort
  intro t i
  simp only [Var.reindex_mapSorts, Renaming.mapSorts_apply, mapSub_apply]

/-- Reading a replacement at a transported sort transports the replacement itself. -/
private theorem transportedReplacement {A : Signature.{u}} {G D : List A.SortType} {a b : A.SortType}
    (e : a = b) (θ : Substitution A G D) (j : Var G a) (x : Term A D a) (hx : θ j = x) :
    θ (e ▸ j : Var G b) = (e ▸ x : Term A D b) := by
  cases e
  exact hx

/-- Naming a substituted atom keeps the full expansion of its argument terms. -/
private theorem atomicSubstitute (θ : Substitution S Γ Δ) (a : Atomic S Γ) :
    n.formula (a.substitute θ) = (n.formula (.atom a)).substitute (n.mapSub θ) := by
  cases a with
  | eq x y =>
    rw [Atomic.substitute_eq, formula_termEq]
    exact congrArg₂ Formula.termEq (mapSub_apply n θ x).symm (mapSub_apply n θ y).symm
  | rel r xs =>
    rw [Atomic.substitute_rel, formula_termRel, subArgs]
    rfl
  | domain p xs =>
    rw [Atomic.substitute_domain, formula_termDomain, subArgs]
    rfl
  | graph op xs y =>
    rw [Atomic.substitute_graph, formula_termGraph, subArgs]
    congr 1
    symm
    exact transportedReplacement (congrArg Arity.output (n.operationArity op)) _ _ _ (mapSub_apply n θ y)

/-- Naming a substituted positive formula preserves its actual written syntax. -/
theorem formula_substitute (θ : Substitution S Γ Δ) (p : Formula S Γ) :
    n.formula (p.substitute θ) = (n.formula p).substitute (n.mapSub θ) := by
  induction p generalizing Δ with
  | atom a => exact atomicSubstitute n θ a
  | truth => rfl
  | falsehood => rfl
  | conj p q hp hq => exact congrArg₂ Formula.conj (hp θ) (hq θ)
  | disj p q hp hq => exact congrArg₂ Formula.disj (hp θ) (hq θ)
  | ex p hp => simpa only [Formula.substitute_ex, formula_ex, mapSub_lift] using congrArg Formula.ex (hp θ.lift)

/-- Map both parts of a primitive profile along a sort function. -/
private def mappedArity {A B : Type u} (f : A → B) (a : Arity A) : Arity B :=
  ⟨a.inputs.map f, f a.output⟩

/-- Naming an application at a transported profile transports the renamed profile. -/
private theorem nameAtApp (op : Operation S) {a : Arity S.SortType} (h : op.arity = a)
    (xs : ∀ {b}, Var a.inputs b → Term S Γ b) :
    n.term (Term.reindexedApp op h xs) = Term.reindexedApp (n.operation op)
      ((n.operationArity op).symm.trans (congrArg (mappedArity n.onSort) h))
      (Var.reindex n.onSort (fun i => n.term (xs i))) := by
  cases h
  exact term_namedApp n op xs

/-- Position reading with a context equality maps every original argument exactly once. -/
private theorem argsTwice {R : Signature.{u}} (m : SignatureNames T R)
    {Λ : List S.SortType} {K : List R.SortType} (hG : (Γ.map n.onSort).map m.onSort = K)
    (xs : ∀ {a}, Var Λ a → Term S Γ a)
    (ys : ∀ {a}, Var (Λ.map (m.onSort ∘ n.onSort)) a → Term R K a)
    (atPos : ∀ {a} (i : Var Λ a), (m.term (n.term (xs i))).castContext hG =
      ys (i.mapSorts (m.onSort ∘ n.onSort))) :
    ∀ {a} (i : Var ((Λ.map n.onSort).map m.onSort) a),
      (Var.reindex m.onSort (C := fun t => Term R _ t)
        (fun j => m.term (Var.reindex n.onSort (fun k => n.term (xs k)) j)) i).castContext hG =
        ys (Renaming.castContext List.map_map i) := by
  let P {t} (i : Var ((Λ.map n.onSort).map m.onSort) t) :=
    (Var.reindex m.onSort (C := fun t => Term R _ t)
      (fun j => m.term (Var.reindex n.onSort (fun k => n.term (xs k)) j)) i).castContext hG =
      ys (Renaming.castContext List.map_map i)
  intro t j
  refine Var.forall_mapSorts m.onSort (P := @P) ?_ j
  intro t j
  refine Var.forall_mapSorts n.onSort (P := fun i => P (i.mapSorts m.onSort)) ?_ j
  intro a i
  dsimp only [P]
  simpa only [Var.reindex_mapSorts, Renaming.castContext_mapSorts_twice] using atPos i

/-- An application transported to another profile and context is determined by its argument positions. -/
private theorem appAtPositions {A : Signature.{u}} {G K : List A.SortType} {a b : Arity A.SortType}
    {op op' : Operation A} (hop : op = op') (p : op.arity = a) (q : op'.arity = b)
    (hG : G = K) (hab : a = b)
    (xs : ∀ {t}, Var a.inputs t → Term A G t) (ys : ∀ {t}, Var b.inputs t → Term A K t)
    (hx : ∀ {t} (i : Var a.inputs t),
      (xs i).castContext hG = ys (Renaming.castContext (congrArg Arity.inputs hab) i)) :
    HEq ((Term.reindexedApp op p xs).castContext hG) (Term.reindexedApp op' q ys) := by
  subst op' K b
  have e : @xs = @ys := by funext t i; exact hx i
  cases e
  rfl

/-- The same term is obtained by two successive name maps or their pointwise composite. -/
theorem term_comp {R : Signature.{u}} (m : SignatureNames T R) (c : SignatureNames S R)
    (hs : c.onSort = m.onSort ∘ n.onSort)
    (ho : ∀ op, m.operation (n.operation op) = c.operation op) (t : Term S Γ s) :
    HEq (m.term (n.term t)) (c.term t) := by
  let ctxt (G : List S.SortType) : (G.map n.onSort).map m.onSort = G.map c.onSort :=
    List.map_map.trans (congrArg (fun f => G.map f) hs.symm)
  have aux {G : List S.SortType} {a : S.SortType} (x : Term S G a) :
      HEq ((m.term (n.term x)).castContext (ctxt G)) (c.term x) := by
    cases c with
    | mk cs ct cr cp cq ht hr hp hq =>
      dsimp only at hs
      subst cs
      apply heq_of_eq
      induction x with
      | @var E a i =>
        exact (Term.var_cast_context (ctxt E) _).trans
          (congrArg Term.var (Renaming.castContext_mapSorts_twice _ _ i))
      | @app E op xs ih =>
        rw [term_namedApp, nameAtApp, term_namedApp]
        apply eq_of_heq
        apply appAtPositions (ho op) _ _ _ (congrArg (fun l =>
          (⟨l, m.onSort (n.onSort op.arity.output)⟩ : Arity R.SortType)) List.map_map)
        apply argsTwice
        intro a i
        simpa only [Var.reindex_mapSorts] using ih i
      | @letBind E b a x body hx hb =>
        have castLet {G K : List R.SortType} {t v : R.SortType} (e : G = K)
            (x : Term R G t) (y : Term R (t :: G) v) :
            (x.letBind y).castContext e = (x.castContext e).letBind (y.castContext (congrArg (List.cons t) e)) := by
          cases e
          rfl
        exact (castLet _ _ _).trans (congrArg₂ Term.letBind hx hb)
  exact (cast_heq (congrArg (fun G => Term R G (m.onSort (n.onSort s))) (ctxt Γ)) _).symm.trans (aux t)

/-- Transporting the argument context reindexes the position supplied to a renaming. -/
private theorem castInputsApply {A : Type u} {G K D : List A} (h : G = K) (r : Renaming G D)
    {s : A} (j : Var K s) :
    (h ▸ r : Renaming K D) j = r (Renaming.castContext h.symm j) := by
  cases h
  rfl

/-- Twice naming an argument map commutes with the two arity identifications. -/
private theorem inputsComp {A B C : Type u} {Λ G : List A} {K : List B} {D : List C}
    (f : A → B) (g : B → C) (e : Λ.map f = K) (d : K.map g = D)
    (h : Λ.map (g ∘ f) = D) (r : Renaming Λ G) :
    @Renaming.comp _ D ((G.map f).map g) (G.map (g ∘ f))
      (Renaming.castContext List.map_map)
      (d ▸ Renaming.mapSorts g (e ▸ Renaming.mapSorts f r : Renaming K _)) =
      (h ▸ Renaming.mapSorts (g ∘ f) r) := by
  cases e
  cases d
  funext s j
  change _ = (h ▸ Renaming.mapSorts (g ∘ f) r : Renaming _ _) j
  rw [castInputsApply h]
  exact congrFun (congrFun (Renaming.castContext_comp_mapSorts_twice f g r) s) j

/-- Twice naming a result variable agrees with naming it by the composite, including output transports. -/
private theorem outputComp {A B C : Type u} {G : List A} {s : A} {b : B} {c : C}
    (f : A → B) (g : B → C) (e : f s = b) (d : g b = c) (h : g (f s) = c) (y : Var G s) :
    Renaming.castContext List.map_map
      (d ▸ (e ▸ y.mapSorts f : Var (G.map f) b).mapSorts g : Var ((G.map f).map g) c) =
        (h ▸ y.mapSorts (g ∘ f)) := by
  subst b c
  exact Renaming.castContext_mapSorts_twice _ _ y

/-- The composite operation name may be replaced by an equal operation in its graph atom. -/
private theorem graphComp {A : Signature.{u}} {G : List A.SortType} {op op' : Operation A}
    (e : op = op') {a : Arity A.SortType} (h : a = op.arity) (h' : a = op'.arity)
    (r : Renaming a.inputs G) (y : Var G a.output) :
    atGraph op h r y = atGraph op' h' r y := by
  cases e
  rfl

/-- Two successive changes of declaration names give the formula of their pointwise composite. -/
theorem formula_comp {R : Signature.{u}} (m : SignatureNames T R) (c : SignatureNames S R)
    (hs : c.onSort = m.onSort ∘ n.onSort)
    (hr : ∀ r, m.onRel (n.onRel r) = c.onRel r)
    (hp : ∀ p, m.onPartial (n.onPartial p) = c.onPartial p)
    (ho : ∀ op, m.operation (n.operation op) = c.operation op) (p : Formula S Γ) :
    HEq (m.formula (n.formula p)) (c.formula p) := by
  cases c with
  | mk cs ct cr cp cq ht hi hd hq =>
    dsimp only at hs hr hp
    subst cs
    have er : m.onRel ∘ n.onRel = cr := funext hr
    have ep : m.onPartial ∘ n.onPartial = cp := funext hp
    subst cr cp
    let c : SignatureNames S R := ⟨_, ct, _, _, cq, ht, hi, hd, hq⟩
    have aux {G : List S.SortType} (q : Formula S G) :
        (m.formula (n.formula q)).castContext List.map_map = c.formula q := by
      induction q with
      | truth => exact Formula.castContext_truth _
      | falsehood => exact Formula.castContext_falsehood _
      | conj p q h k => exact (Formula.castContext_conj _ _ _).trans (congrArg₂ Formula.conj h k)
      | disj p q h k => exact (Formula.castContext_disj _ _ _).trans (congrArg₂ Formula.disj h k)
      | ex p h => exact (Formula.castContext_ex _ _).trans (congrArg Formula.ex h)
      | atom a =>
        rw [Formula.castContext_eq_rename]
        cases a with
        | eq x y =>
          exact congrArg₂ (fun i j => Formula.atom (.eq i j))
            (Renaming.castContext_mapSorts_twice _ _ x) (Renaming.castContext_mapSorts_twice _ _ y)
        | rel r xs =>
          exact congrArg (fun (z : Renaming _ _) => Formula.atom (Atomic.rel _ z))
            (inputsComp _ _ (n.relInputs r) (m.relInputs _) (c.relInputs r) xs)
        | domain p xs =>
          exact congrArg (fun (z : Renaming _ _) => Formula.atom (Atomic.domain _ z))
            (inputsComp _ _ (congrArg Arity.inputs (n.partialArity p)) (congrArg Arity.inputs (m.partialArity _))
              (congrArg Arity.inputs (c.partialArity p)) xs)
        | graph op xs y =>
          let tag := ho op
          let h := (c.operationArity op).trans (congrArg Operation.arity tag.symm)
          refine (congrArg₂ (fun (r : Renaming _ _) z => Formula.atom (Atomic.graph _ r z))
            (inputsComp _ _ (congrArg Arity.inputs (n.operationArity op))
              (congrArg Arity.inputs (m.operationArity _)) (congrArg Arity.inputs h) xs)
            (outputComp n.onSort m.onSort (congrArg Arity.output (n.operationArity op))
              (congrArg Arity.output (m.operationArity _)) (congrArg Arity.output h) y)).trans ?_
          exact congrArg Formula.atom (graphComp tag h (c.operationArity op) _ _)
    exact (cast_heq (congrArg (Formula R) (List.map_map (f := n.onSort) (g := m.onSort) (l := Γ))) _).symm.trans
      (heq_of_eq (aux p))

/-- Naming and renaming commute even when the primitive input list uses an arity transport. -/
private theorem renamedInputs {Λ : List S.SortType} {K : List T.SortType} (h : Λ.map n.onSort = K)
    (σ : Renaming Λ Γ) (ρ : Renaming Γ Δ) :
    (h ▸ Renaming.mapSorts n.onSort (Renaming.comp ρ σ) : Renaming K _) =
      @Renaming.comp _ K _ _ (ρ.mapSorts n.onSort) (h ▸ σ.mapSorts n.onSort) := by
  cases h
  exact Renaming.mapSorts_comp _ _ _

/-- A position map carries the result sort transport through to the renamed position. -/
private theorem renameOutput {A : Type u} {G D : List A} {s t : A} (h : s = t)
    (ρ : Renaming G D) (y : Var G s) : (h ▸ ρ y : Var D t) = ρ (h ▸ y : Var G t) := by
  cases h
  rfl

/-- Naming a positive formula commutes with every map of its free positions. -/
theorem formula_rename (ρ : Renaming Γ Δ) (p : Formula S Γ) :
    n.formula (p.rename ρ) = (n.formula p).rename (ρ.mapSorts n.onSort) := by
  induction p generalizing Δ with
  | atom a =>
    cases a with
    | eq x y =>
      exact congrArg₂ (fun i j => Formula.atom (.eq i j))
        (Renaming.mapSorts_apply _ _ _).symm (Renaming.mapSorts_apply _ _ _).symm
    | rel r xs =>
      exact congrArg (fun z : Renaming _ _ => Formula.atom (Atomic.rel _ z))
        (renamedInputs n (n.relInputs r) xs ρ)
    | domain p xs =>
      exact congrArg (fun z : Renaming _ _ => Formula.atom (Atomic.domain _ z))
        (renamedInputs n (congrArg Arity.inputs (n.partialArity p)) xs ρ)
    | graph op xs y =>
      apply congrArg₂ (fun (z : Renaming _ _) j => Formula.atom (Atomic.graph (n.operation op) z j))
      · exact renamedInputs n _ xs ρ
      · rw [← Renaming.mapSorts_apply]
        exact renameOutput _ _ _
  | truth => rfl
  | falsehood => rfl
  | conj p q hp hq => exact congrArg₂ Formula.conj (hp ρ) (hq ρ)
  | disj p q hp hq => exact congrArg₂ Formula.disj (hp ρ) (hq ρ)
  | ex p hp =>
    simpa only [Formula.rename_ex, formula_ex, Renaming.mapSorts_lift] using
      congrArg Formula.ex (hp (Renaming.lift ρ))

end SHIGURE.SignatureNames
