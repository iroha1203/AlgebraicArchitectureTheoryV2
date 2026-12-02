import Formal.SHIGURE.Part3.SemanticChanges.NativeCartesianInputs
import Formal.SHIGURE.Part1.Pullback
import Formal.SHIGURE.Part1.SyntacticComparison
import Formal.SHIGURE.Part1.DerivationLemmas

/-!
# Written translations in Cartesian set models

A native program is a Part I term or positive formula. Its typing derivations
identify the domain on which its value exists. Soundness evaluates the term
there in an independently supplied target model. Theorem 2.4 identifies these
values and predicates with the primitive diagrams of model pullback.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.NativeCartesian

variable {S T : Theory.{u}}

/-- A term whose definedness is provable on precisely the specified predicate. -/
structure GuardedTerm (T : Theory.{u}) {Γ : List T.signature.SortType}
    (p : Formula T.signature Γ) (s : T.signature.SortType) where
  /-- The written term for the value. -/
  term : Term T.signature Γ s
  /-- The domain implies that the value exists. -/
  defined : Derivation T p term.defined
  /-- Every defined value belongs to the specified domain. -/
  inDomain : Derivation T term.defined p

/-- On the original variables, a primitive term is defined exactly when its graph has an output. -/
private def primitiveDefined (T : Theory.{u}) (op : Operation T.signature) :
    Derivation T (Term.primitive op).defined (GraphAxiom.hasOutput op) ×
      Derivation T (GraphAxiom.hasOutput op) (Term.primitive op).defined :=
  let d := Derivation.primitiveGraph (T := T) op (fun i => Var.there i) .here
  ⟨d.1.existsMono, d.2.existsMono⟩

/-- The programs of the native mode are the original terms with their derivations and positive formulas. -/
def language (T : Theory.{u}) : PrimitiveProgramLanguage T.signature where
  Term Γ s := Σ t : Term T.signature Γ s, Derivation T .truth t.defined
  Predicate := Formula T.signature
  Guarded := GuardedTerm T
  total f := ⟨Term.primitive (.total f), .cut (.graph (.totality f)) (primitiveDefined T (.total f)).2⟩
  quantity q := ⟨Term.primitive (.quantity q), .cut (.graph (.quantityTotality q))
    (primitiveDefined T (.quantity q)).2⟩
  relation r := .atom (.rel r (fun i => i))
  domain p := .atom (.domain p (fun i => i))
  partialValue p := ⟨Term.primitive (.partialOp p),
    .cut (.graph (.domainImpliesGraph p)) (primitiveDefined T (.partialOp p)).2,
    .cut (primitiveDefined T (.partialOp p)).1 (.existsElimPlain (.graph (.graphImpliesDomain p)))⟩

/-- Evaluate a term from its derivation at an assignment satisfying the hypothesis. -/
private noncomputable def value (B : Model T) {Γ s} {p : Formula T.signature Γ}
    (t : Term T.signature Γ s) (d : Derivation T p t.defined) (a : Assignment B.obj.carrier Γ)
    (h : p.Holds B.obj a) : B.obj.carrier s :=
  Interpretation.definedValue B.obj t a (d.sound B.obj B.property a h)

/-- A primitive program's selected value lies in the actual primitive graph of the target. -/
private theorem primitiveValue_graph (B : Model T) (op : Operation T.signature)
    {p : Formula T.signature op.arity.inputs} (d : Derivation T p (Term.primitive op).defined)
    (a : Assignment B.obj.carrier op.arity.inputs) (h : p.Holds B.obj a) :
    B.obj.Graph op a (value B _ d a h) :=
  (Term.primitive_evaluates_iff B.obj op a _).mp (Interpretation.evaluates_definedValue _ _ _ _)

/-- Soundness evaluates each written term on its specified domain in the target model. -/
noncomputable def evaluation (T : Theory.{u}) : TargetProgramEvaluation (rule T) (language T) where
  term B _ _ e := ↾fun a => value B e.1 e.2 a True.intro
  predicate B _ p := predicateMono {a | p.Holds B.obj a}
  guarded B _ _ _ e := ↾fun a => value B e.term e.defined a.val a.property
  total_eval B f := by
    apply ConcreteCategory.hom_ext (C := Type u)
    intro a
    exact ((B.obj.graph_total_iff f a _).mp (primitiveValue_graph B (.total f) ((language T).total f).2 a True.intro)).symm
  quantity_eval B q := by
    apply ConcreteCategory.hom_ext (C := Type u)
    intro a
    exact ((B.obj.graph_quantity_iff q a _).mp (primitiveValue_graph B (.quantity q) ((language T).quantity q).2 a True.intro)).symm
  relation_eval _ _ := ⟨Iso.refl _, Category.id_comp _⟩
  domain_eval _ _ := ⟨Iso.refl _, Category.id_comp _⟩
  guarded_eval B p := by
    apply ConcreteCategory.hom_ext (C := Type u)
    intro a
    obtain ⟨_, h⟩ := (B.obj.graph_partial_iff p a.val _).mp
      (primitiveValue_graph B (.partialOp p) ((language T).partialValue p).defined a.val a.property)
    exact h.symm

/-- The translation and the original admissibility proofs select all five replacement programs. -/
def programs (i : Interpretation S T) : WrittenPrimitivePrograms (language T) i.onSort where
  total f := ⟨i.translation.operation (.total f), i.total f⟩
  quantity q := ⟨i.translation.operation (.quantity q), i.quantity q⟩
  relation := i.translation.relation
  domain := i.translation.partialDomain
  partialValue p := ⟨i.translation.operation (.partialOp p), i.partialDefined p, i.definedPartial p⟩

/-- Every Part I model homomorphism supplies all the Cartesian preservation diagrams. -/
def ofModelHom {A B : Model T} (f : A ⟶ B) :
    (show (rule T).Category from A) ⟶ (show (rule T).Category from B) :=
  ⟨fun s => ↾(f.hom.onSort s), {
    total op := ConcreteCategory.hom_ext (C := Type u) _ _ (f.hom.total_comm op)
    relation r := ⟨↾fun x => ⟨x.val.map f.hom.onSort, f.hom.relation_mem r _ x.property⟩, rfl⟩
    partialOp p := ⟨↾fun x => ⟨x.val.map f.hom.onSort, f.hom.partial_mem p _ x.property⟩,
      rfl, ConcreteCategory.hom_ext (C := Type u) _ _ (fun x => (f.hom.partial_comm p x).symm)⟩
    quantity q := ConcreteCategory.hom_ext (C := Type u) _ _ (f.hom.quantity_comm q) }⟩

/-- A Cartesian factorization through a subtype inclusion gives membership of the mapped input. -/
private theorem factor_mem {X Y : Type u} {p : Set X} {q : Set Y} (f : X ⟶ Y)
    (fac : ∃ k : (↥p : Type u) ⟶ (↥q : Type u), k ≫ (predicateMono q).arrow = (predicateMono p).arrow ≫ f)
    (x : p) : f x.val ∈ q := by
  obtain ⟨k, h⟩ := fac
  change (fun a : p => (k a).val) = (fun a : p => f a.val) at h
  have hx := congrFun h x
  exact hx ▸ (k x).property

/-- Recover the ordinary model arrow from its primitive preservation diagrams. -/
def toModelHom {A B : (rule T).Category} (f : A ⟶ B) : (show Model T from A) ⟶ (show Model T from B) :=
  ObjectProperty.homMk {
    onSort := fun s x => f.val s x
    total_comm op xs := ConcreteCategory.congr_hom (C := Type u) (f.property.total op) xs
    quantity_comm q xs := ConcreteCategory.congr_hom (C := Type u) (f.property.quantity q) xs
    relation_mem r xs h := factor_mem _ (f.property.relation r) ⟨xs, h⟩
    partial_mem p xs h := factor_mem _ (by obtain ⟨k, hk, _⟩ := f.property.partialOp p; exact ⟨k, hk⟩) ⟨xs, h⟩
    partial_comm p xs := by
      obtain ⟨k, hk, hv⟩ := f.property.partialOp p
      change (fun a : (show Model T from A).obj.partialDomain p => (k a).val) =
        (fun a => a.val.map (fun s x => f.val s x)) at hk
      have he := congrFun hk xs
      let target : (show Model T from B).obj.partialDomain p :=
        ⟨xs.val.map (fun s x => f.val s x), he ▸ (k xs).property⟩
      have same : k xs = target := Subtype.ext he
      exact (ConcreteCategory.congr_hom (C := Type u) hv xs).symm.trans
        (congrArg ((show Model T from B).obj.partialValue p) same) }

/-- The Cartesian structure rule presents all and exactly the arrows of the Part I model category. -/
def modelHomEquiv (A B : (rule T).Category) : (A ⟶ B) ≃ ((show Model T from A) ⟶ (show Model T from B)) where
  toFun := toModelHom
  invFun := ofModelHom
  left_inv _ := Subtype.ext (funext fun _ => ConcreteCategory.hom_ext (C := Type u) _ _ (fun _ => rfl))
  right_inv _ := Model.hom_ext (fun _ _ => rfl)

/-- Model pullback in Cartesian presentations, on objects and on every model homomorphism. -/
noncomputable def pullback (i : Interpretation S T) : (rule T).Category ⥤ (rule S).Category where
  obj B := i.pullbackModel B
  map f := ofModelHom (i.pullback.map (toModelHom f))
  map_id _ := Subtype.ext (funext fun _ => ConcreteCategory.hom_ext (C := Type u) _ _ (fun _ => rfl))
  map_comp _ _ := Subtype.ext (funext fun _ => ConcreteCategory.hom_ext (C := Type u) _ _ (fun _ => rfl))

/-- The application of the actual model pullback uses the target carrier at the written sort. -/
theorem carrierEq (i : Interpretation S T) (B : (rule T).Category) (s : S.signature.SortType) :
    (rule S).carrier ((pullback i).obj B) s = (rule T).carrier B (i.onSort s) := rfl

/-- Restrict an isomorphism of inputs to the inverse image of the actual target predicate. -/
private def predicateRestriction {X Y : Type u} (g : X ≅ Y) (p : Set X) (q : Set Y)
    (agrees : ∀ a : X, a ∈ p ↔ g.hom a ∈ q) :
    PredicateIdentification (predicateMono p) (reindexPredicate g.symm (predicateMono q)) where
  iso := Equiv.toIso {
    toFun := fun x : p => (⟨g.hom x.val, (agrees x.val).mp x.property⟩ : q)
    invFun := fun y : q => (⟨g.inv y.val, (agrees _).mpr (by rw [inv_hom_id_apply]; exact y.property)⟩ : p)
    left_inv := fun _ => Subtype.ext (by simp)
    right_inv := fun _ => Subtype.ext (by simp) }
  inclusion := ConcreteCategory.hom_ext (C := Type u) _ _ (fun x => hom_inv_id_apply g x.val)

/-- The graph comparison of Theorem 2.4 determines the value of an interpreted total or partial term. -/
private theorem pullbackValue (i : Interpretation S T) (B : Model T) (op : Operation S.signature)
    (xs : Assignment (i.pullbackModel B).obj.carrier op.arity.inputs)
    (y : (i.pullbackModel B).obj.carrier op.arity.output)
    (hy : (i.pullbackModel B).obj.Graph op xs y) {p}
    (d : Derivation T p (i.translation.operation op).defined) (h : p.Holds B.obj (xs.mapSorts i.onSort)) :
    y = value B (i.translation.operation op) d (xs.mapSorts i.onSort) h :=
  Term.evaluates_unique B.obj _ _ ((i.pullback_graph_iff B.obj B.property op xs y).mp hy)
    (Interpretation.evaluates_definedValue _ _ _ _)

/-- All five primitive comparisons follow from the actual native translation and model pullback. -/
noncomputable def agreement (i : Interpretation S T) :
    PrimitivePullbackAgreement (r₀ := rule S) (r₁ := rule T) (σ := i.onSort)
      (D := inputs S T i.onSort) (L := language T) (evaluation T) (pullback i) (carrierEq i) (programs i) := by
  intro B
  let M : Model T := B
  let N := i.pullbackModel M
  refine {
    total := fun f => ?_
    quantity := fun q => ?_
    relation := fun r => predicateRestriction ((inputs S T i.onSort).input _ M.obj.carrier)
      (N.obj.relation r) {x | (i.translation.relation r).Holds M.obj x}
      (i.pullback_relation_iff M.obj M.property r)
    domain := fun p => predicateRestriction ((inputs S T i.onSort).input _ M.obj.carrier)
      (N.obj.partialDomain p) {x | (i.translation.partialDomain p).Holds M.obj x}
      (i.pullback_partialDomain_iff M.obj M.property p)
    partialValue := fun p => ?_ }
  · apply ConcreteCategory.hom_ext (C := Type u)
    intro xs
    exact pullbackValue i M (.total f) xs _ ((N.obj.graph_total_iff f xs _).mpr rfl) (i.total f) True.intro
  · apply ConcreteCategory.hom_ext (C := Type u)
    intro xs
    exact (pullbackValue i M (.partialOp p) xs.val _
      ((N.obj.graph_partial_iff p xs.val _).mpr ⟨xs.property, rfl⟩)
      (i.partialDefined p) ((i.pullback_partialDomain_iff M.obj M.property p xs.val).mp xs.property)).symm
  · apply ConcreteCategory.hom_ext (C := Type u)
    intro xs
    exact pullbackValue i M (.quantity q) xs _ ((N.obj.graph_quantity_iff q xs _).mpr rfl) (i.quantity q) True.intro

end SHIGURE.SemanticChanges.NativeCartesian
