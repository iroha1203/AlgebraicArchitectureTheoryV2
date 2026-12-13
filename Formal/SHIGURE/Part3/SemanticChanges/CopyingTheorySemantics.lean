import Formal.SHIGURE.Part3.SemanticChanges.TheorySemanticsAssembly
import Formal.SHIGURE.Part1.NameOnlyInterpretations
import Formal.SHIGURE.Part2.Recovery.CopyingBaseChange
import Formal.SHIGURE.Part2.Recovery.LocalLawDescent

/-! # Actual copying-model interpretation semantics

## Implementation notes

The original formula and functional-graph constructions are retained. Named
reduct equality is derived from actual formula interpretation. The public rows
and their proved unit/composition laws allow context families to reuse the same
coherence rather than reconstructing copying models.
-/

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u v w
noncomputable section
namespace SHIGURE.SemanticChanges
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace CopyingTheory
open SHIGURE.Copying

variable {S T W : Theory.{u}} {B B' : Scheme.{u}}

/-- Chapter 4's locally split structures with all preserving sheaf morphisms. -/
abbrev Models (T : Theory.{u}) (B : Scheme.{u}) := (zariskiCopyingProperty T B).FullSubcategory

/-- Membership of a retyped tuple in the sheaf interpretation of a formula. -/
def predicate (i : Interpretation S T) (A : Models T B) {Γ : List S.signature.SortType}
    (p : Formula T.signature (Γ.map i.onSort)) :=
  (A.obj.interpretFormula p).preimage (renameTuple i.onSort A.obj.carrier Γ)

/-- The sheaf interpretation of the graph of a translated operation. -/
def Graph (i : Interpretation S T) (A : Models T B) (op : Operation S.signature)
    (U : (Over B)ᵒᵖ) (x : (sheafTuple (A.obj.carrier ∘ i.onSort) op.arity.inputs).val.obj U)
    (y : (A.obj.carrier (i.onSort op.arity.output)).val.obj U) : Prop :=
  Assignment.cons (X := fun s => (A.obj.carrier s).val.obj U) (s := i.onSort op.arity.output) y
    ((renameTuple i.onSort A.obj.carrier op.arity.inputs).val.app U x) ∈
    (A.obj.interpretFormula (i.translation.operation op).graph).carrier.obj U

/-- Setting 7.1 copying soundness step. On the model's splitting cover each derivation gives a Law,
which then holds by locality. -/
private theorem derived_law (A : Models T B) {Γ : List T.signature.SortType}
    {p q : Formula T.signature Γ} (d : Derivation T p q) :
    A.obj.holdsLaw (⟨Γ, p, q⟩ : Law T.signature) := by
  obtain ⟨C, split⟩ := A.property.1
  apply holdsLaw_of_openCover C A.obj
  intro j
  obtain ⟨M, ⟨e⟩⟩ := split j
  apply SheafStructure.holdsLaw_of_iso e.symm
  exact constantStructure_holdsLaw M.obj _ (d.sound M.obj M.property)

/-- Sectionwise computation of restriction on a head and tail tuple. -/
private theorem tuple_restrict_cons {C : Type v} [Category.{w} C]
    {J : GrothendieckTopology C} {K : Type u} (A : K → Sheaf J (Type u))
    {Γ : List K} {s : K} {U V : Cᵒᵖ} (g : U ⟶ V)
    (y : (A s).val.obj U) (x : (sheafTuple A Γ).val.obj U) :
    (sheafTuple A (s :: Γ)).val.map g
      (Assignment.cons (X := fun t => (A t).val.obj U) y x) =
    Assignment.cons (X := fun t => (A t).val.obj V) ((A s).val.map g y)
      ((sheafTuple A Γ).val.map g x) := by
  apply Assignment.ext
  intro t v
  cases v <;> rfl

/-- Sectionwise computation of a preserving tuple map on a head and tail. -/
private theorem tuple_map_cons {C : Type v} [Category.{w} C]
    {J : GrothendieckTopology C} {K : Type u} {A D : K → Sheaf J (Type u)}
    (h : ∀ t, A t ⟶ D t) {Γ : List K} {s : K} (U : Cᵒᵖ)
    (y : (A s).val.obj U) (x : (sheafTuple A Γ).val.obj U) :
    (sheafTupleMap h (s :: Γ)).val.app U
      (Assignment.cons (X := fun t => (A t).val.obj U) y x) =
    Assignment.cons (X := fun t => (D t).val.obj U) ((h s).val.app U y)
      ((sheafTupleMap h Γ).val.app U x) := by
  apply Assignment.ext
  intro t v
  cases v <;> rfl

/-- Sectionwise computation of variable renaming without relying on delta matching. -/
private theorem tuple_rename_apply {C : Type v} [Category.{w} C]
    {J : GrothendieckTopology C} {K : Type u} (A : K → Sheaf J (Type u))
    {Γ Δ : List K} (ρ : Renaming Γ Δ) (U : Cᵒᵖ) (a : (sheafTuple A Δ).val.obj U) :
    (sheafTupleRename A ρ).val.app U a =
      Assignment.pull (X := fun t => (A t).val.obj U) a ρ := rfl

/-- Sectionwise computation of sort retyping without inverse-family inference. -/
private theorem tuple_retype_apply {K L : Type u} (g : K → L) (A : L → ZariskiSheaf B)
    (Γ : List K) (U : (Over B)ᵒᵖ) (a : (sheafTuple (A ∘ g) Γ).val.obj U) :
    (renameTuple g A Γ).val.app U a =
      Assignment.mapSorts (X := fun t => (A t).val.obj U) g a := rfl

/-- Setting 7.1 copying helper. Restriction of satisfying sections keeps a translated operation
graph stable when constructing its sheaf map. -/
private theorem graph_restrict (i : Interpretation S T) (A : Models T B)
    (op : Operation S.signature) {U V : (Over B)ᵒᵖ} (g : U ⟶ V)
    {x : (sheafTuple (A.obj.carrier ∘ i.onSort) op.arity.inputs).val.obj U}
    {y : (A.obj.carrier (i.onSort op.arity.output)).val.obj U}
    (h : Graph i A op U x y) :
    Graph i A op V
      ((sheafTuple (A.obj.carrier ∘ i.onSort) op.arity.inputs).val.map g x)
      ((A.obj.carrier (i.onSort op.arity.output)).val.map g y) := by
  have h' := (A.obj.interpretFormula (i.translation.operation op).graph).carrier.map g h
  have hn := FunctorToTypes.naturality _ _
    (renameTuple i.onSort A.obj.carrier op.arity.inputs).val g x
  change (sheafTuple A.obj.carrier
    (i.onSort op.arity.output :: op.arity.inputs.map i.onSort)).val.map g
      (Assignment.cons (X := fun s => (A.obj.carrier s).val.obj U) y
        ((renameTuple i.onSort A.obj.carrier op.arity.inputs).val.app U x)) ∈
    (A.obj.interpretFormula (i.translation.operation op).graph).carrier.obj V at h'
  rw [tuple_restrict_cons] at h'
  rw [← hn] at h'
  exact h'

/-- Setting 7.1 copying helper. Preservation of the translated graph by a model morphism supplies
the value comparison for its pullback. -/
private theorem graph_map (i : Interpretation S T) {A D : Models T B}
    (h : A ⟶ D) (op : Operation S.signature) (U : (Over B)ᵒᵖ)
    {x : (sheafTuple (A.obj.carrier ∘ i.onSort) op.arity.inputs).val.obj U}
    {y : (A.obj.carrier (i.onSort op.arity.output)).val.obj U}
    (hy : Graph i A op U x y) :
    Graph i D op U
      ((sheafTupleMap (fun s => h.hom.onSort (i.onSort s)) op.arity.inputs).val.app U x)
      ((h.hom.onSort (i.onSort op.arity.output)).val.app U y) := by
  have hm := h.hom.preservesFormula (i.translation.operation op).graph U _ hy
  have ht := Assignment.mapSorts_map
    (X := fun s => (A.obj.carrier s).val.obj U)
    (Y := fun s => (D.obj.carrier s).val.obj U)
    i.onSort x (fun s => (h.hom.onSort s).val.app U)
  rw [tuple_map_cons] at hm
  change Assignment.cons (X := fun s => (D.obj.carrier s).val.obj U)
    ((h.hom.onSort (i.onSort op.arity.output)).val.app U y)
    (((x.map (fun s => (h.hom.onSort (i.onSort s)).val.app U))).mapSorts
      (X := fun s => (D.obj.carrier s).val.obj U) i.onSort) ∈
    (D.obj.interpretFormula (i.translation.operation op).graph).carrier.obj U
  rw [ht]
  exact hm

/-- Setting 7.1 copying helper. Positivity transports membership along model maps for both
translated relations and partial domains. -/
private theorem predicate_map (i : Interpretation S T) {A D : Models T B}
    (h : A ⟶ D) {Γ : List S.signature.SortType}
    (p : Formula T.signature (Γ.map i.onSort)) (U : (Over B)ᵒᵖ)
    {x : (sheafTuple (A.obj.carrier ∘ i.onSort) Γ).val.obj U}
    (hx : x ∈ (predicate i A p).carrier.obj U) :
    (sheafTupleMap (fun s => h.hom.onSort (i.onSort s)) Γ).val.app U x ∈
      (predicate i D p).carrier.obj U := by
  have hm := h.hom.preservesFormula p U _ hx
  change (((x.map fun s => (h.hom.onSort (i.onSort s)).val.app U)).mapSorts
    (X := fun s => (D.obj.carrier s).val.obj U) i.onSort) ∈
    (D.obj.interpretFormula p).carrier.obj U
  change ((x.mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort).map
    fun s => (h.hom.onSort s).val.app U) ∈ (D.obj.interpretFormula p).carrier.obj U at hm
  have ht := Assignment.mapSorts_map
    (X := fun s => (A.obj.carrier s).val.obj U)
    (Y := fun s => (D.obj.carrier s).val.obj U)
    i.onSort x (fun s => (h.hom.onSort s).val.app U)
  rw [ht]
  exact hm

/-- Setting 7.1 substitution helper. Typed tuple reindexing tests satisfaction of a renamed formula
on the original sheaf structure. -/
private theorem mem_formula_rename
    {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    {sig : Signature.{u}} (A : SheafStructure sig J)
    {Γ Δ : List sig.SortType} (p : Formula sig Γ) (ρ : Renaming Γ Δ)
    (U : Cᵒᵖ) (a : (sheafTuple A.carrier Δ).val.obj U) :
    a ∈ (A.interpretFormula (p.rename ρ)).carrier.obj U ↔
      (sheafTupleRename A.carrier ρ).val.app U a ∈
        (A.interpretFormula p).carrier.obj U := by
  induction p generalizing Δ U with
  | atom p =>
    simpa only [Formula.rename_atom, SheafStructure.interpretFormula,
      SheafStructure.mem_interpretAtom_iff_sections] using p.holds_rename ρ (A.sections U) a
  | truth =>
    exact ⟨fun _ => SheafPredicate.mem_truth _ _, fun _ => SheafPredicate.mem_truth _ _⟩
  | falsehood => rfl
  | conj p q hp hq =>
    exact and_congr (hp ρ U a) (hq ρ U a)
  | disj p q hp hq =>
    simp only [Formula.rename_disj, SheafStructure.interpretFormula, SheafPredicate.mem_disj_iff]
    have hs :
        ((A.interpretFormula (p.rename ρ)).carrier ⊔
          (A.interpretFormula (q.rename ρ)).carrier).sieveOfSection a =
        ((A.interpretFormula p).carrier ⊔
          (A.interpretFormula q).carrier).sieveOfSection
            ((sheafTupleRename A.carrier ρ).val.app U a) := by
      ext V g
      exact or_congr (hp ρ (op V) ((sheafTuple A.carrier Δ).val.map g.op a))
        (hq ρ (op V) ((sheafTuple A.carrier Δ).val.map g.op a))
    rw [hs]
  | @ex Γ s p ih =>
    simp only [Formula.rename_ex, SheafStructure.interpretFormula, SheafPredicate.mem_existsAlong_iff]
    have hs :
        (Subfunctor.range
          ((A.interpretFormula (p.rename (Renaming.lift ρ))).carrier.ι ≫
            (sheafTupleRename A.carrier (fun i => Var.there (t := s) i)).val)).sieveOfSection a =
        (Subfunctor.range
          ((A.interpretFormula p).carrier.ι ≫
            (sheafTupleRename A.carrier (fun i => Var.there (t := s) i)).val)).sieveOfSection
              ((sheafTupleRename A.carrier ρ).val.app U a) := by
      ext V g
      constructor
      · rintro ⟨⟨b, hb⟩, he⟩
        refine ⟨⟨b.pull (Renaming.lift ρ), (ih (Renaming.lift ρ) (op V) b).mp hb⟩, ?_⟩
        change b.tail = (sheafTuple A.carrier Δ).val.map g.op a at he
        change (b.pull (Renaming.lift ρ)).tail =
          ((sheafTuple A.carrier Δ).val.map g.op a).pull ρ
        exact congrArg (fun e => e.pull ρ) he
      · rintro ⟨⟨b, hb⟩, he⟩
        let c := Assignment.cons (X := fun t => (A.carrier t).val.obj (op V))
          b.head ((sheafTuple A.carrier Δ).val.map g.op a)
        have hc : c.pull (Renaming.lift ρ) = b := by
          change b.tail = ((sheafTuple A.carrier Δ).val.map g.op a).pull ρ at he
          rw [Assignment.pull_lift_cons, ← he, Assignment.cons_head_tail]
        refine ⟨⟨c, (ih (Renaming.lift ρ) (op V) c).mpr ?_⟩, ?_⟩
        · rw [tuple_rename_apply, hc]
          exact hb
        · rfl
    rw [hs]

/-- Setting 7.1 copying uniqueness step. Two graph witnesses over one assignment can be compared in
a common context by renaming the result variables. -/
private theorem term_graph_unique (A : Models T B) {Γ : List T.signature.SortType}
    {s : T.signature.SortType} (t : Term T.signature Γ s) (U : (Over B)ᵒᵖ)
    (x : (sheafTuple A.obj.carrier Γ).val.obj U)
    {y z : (A.obj.carrier s).val.obj U}
    (hy : Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) y x ∈ (A.obj.interpretFormula t.graph).carrier.obj U)
    (hz : Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) z x ∈ (A.obj.interpretFormula t.graph).carrier.obj U) : y = z := by
  let ρ : Renaming Γ (s :: s :: Γ) := fun i => .there (.there i)
  let a : (sheafTuple A.obj.carrier (s :: s :: Γ)).val.obj U :=
    Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) y
      (Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) z x)
  have hl := derived_law A (Derivation.termGraphFunctional (T := T) t ρ .here (.there .here))
  have hyp : a ∈
      (A.obj.interpretFormula ((t.graphAt ρ .here).conj (t.graphAt ρ (.there .here)))).carrier.obj U := by
    constructor
    · rw [t.graphAt_eq_rename_graph]
      apply (mem_formula_rename A.obj t.graph (Renaming.cons .here ρ) U a).mpr
      rw [tuple_rename_apply]
      have he : a.pull (Renaming.cons .here ρ) =
          Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) y x := by
        apply Assignment.ext
        intro t v
        cases v <;> rfl
      rw [he]
      exact hy
    · rw [t.graphAt_eq_rename_graph]
      apply (mem_formula_rename A.obj t.graph (Renaming.cons (.there .here) ρ) U a).mpr
      rw [tuple_rename_apply]
      have he : a.pull (Renaming.cons (.there .here) ρ) =
          Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) z x := by
        apply Assignment.ext
        intro t v
        cases v <;> rfl
      rw [he]
      exact hz
  exact hl U hyp

/-- Setting 7.1 copying existence step. Definedness gives local graph witnesses whose uniqueness
lets them glue to the section used for evaluation. -/
private theorem term_graph_exists_unique (A : Models T B)
    {Γ : List T.signature.SortType} {s : T.signature.SortType}
    (t : Term T.signature Γ s) (U : (Over B)ᵒᵖ)
    (x : (sheafTuple A.obj.carrier Γ).val.obj U)
    (hx : x ∈ (A.obj.interpretFormula t.defined).carrier.obj U) :
    ∃! y : (A.obj.carrier s).val.obj U,
      Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) y x ∈ (A.obj.interpretFormula t.graph).carrier.obj U := by
  let J := Scheme.zariskiTopology.over B
  let P := A.obj.interpretFormula t.graph
  let project : sheafTuple A.obj.carrier (s :: Γ) ⟶ sheafTuple A.obj.carrier Γ :=
    sheafTupleRename A.obj.carrier (fun i => Var.there (t := s) i)
  let Q : Sieve U.unop := (Subfunctor.range (P.carrier.ι ≫ project.val)).sieveOfSection x
  have hQ : Q ∈ J U.unop := by
    rw [t.defined_eq_ex_graph] at hx
    exact hx
  let ys : Presieve.FamilyOfElements (A.obj.carrier s).val (Q : Presieve U.unop) :=
    fun V g hg => hg.choose.val.head
  have hy (V : Over B) (g : V ⟶ U.unop) (hg : Q g) :
      Assignment.cons (X := fun t => (A.obj.carrier t).val.obj (op V)) (ys g hg) ((sheafTuple A.obj.carrier Γ).val.map g.op x) ∈
        P.carrier.obj (op V) := by
    let b := hg.choose.val
    have he : b.tail = (sheafTuple A.obj.carrier Γ).val.map g.op x := hg.choose_spec
    have hp : b ∈ P.carrier.obj (op V) := hg.choose.property
    have he' : Assignment.cons (X := fun t => (A.obj.carrier t).val.obj (op V)) b.head
        ((sheafTuple A.obj.carrier Γ).val.map g.op x) = b :=
      (congrArg (Assignment.cons (X := fun t => (A.obj.carrier t).val.obj (op V)) b.head) he.symm).trans
        (Assignment.cons_head_tail b)
    change Assignment.cons (X := fun t => (A.obj.carrier t).val.obj (op V)) b.head
      ((sheafTuple A.obj.carrier Γ).val.map g.op x) ∈ P.carrier.obj (op V)
    rw [he']
    exact hp
  have hyc : ys.Compatible := by
    intro V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ he
    have h₁ := P.carrier.map g₁.op (hy V₁ f₁ hf₁)
    have h₂ := P.carrier.map g₂.op (hy V₂ f₂ hf₂)
    change (sheafTuple A.obj.carrier (s :: Γ)).val.map g₁.op
      (Assignment.cons (X := fun t => (A.obj.carrier t).val.obj (op V₁))
        (ys f₁ hf₁) ((sheafTuple A.obj.carrier Γ).val.map f₁.op x)) ∈ P.carrier.obj (op W) at h₁
    change (sheafTuple A.obj.carrier (s :: Γ)).val.map g₂.op
      (Assignment.cons (X := fun t => (A.obj.carrier t).val.obj (op V₂))
        (ys f₂ hf₂) ((sheafTuple A.obj.carrier Γ).val.map f₂.op x)) ∈ P.carrier.obj (op W) at h₂
    rw [tuple_restrict_cons] at h₁ h₂
    have he' :
        (sheafTuple A.obj.carrier Γ).val.map g₁.op
          ((sheafTuple A.obj.carrier Γ).val.map f₁.op x) =
        (sheafTuple A.obj.carrier Γ).val.map g₂.op
          ((sheafTuple A.obj.carrier Γ).val.map f₂.op x) := by
      rw [← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply,
        ← op_comp, ← op_comp, he]
    apply term_graph_unique A t (op W)
      ((sheafTuple A.obj.carrier Γ).val.map g₁.op
        ((sheafTuple A.obj.carrier Γ).val.map f₁.op x))
    · exact h₁
    · rw [he']
      exact h₂
  have hs := ((isSheaf_iff_isSheaf_of_type J (A.obj.carrier s).val).mp
    (A.obj.carrier s).cond) Q hQ
  let y := hs.amalgamate ys hyc
  have hyp : Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) y x ∈ P.carrier.obj U := by
    apply (Subfunctor.isSheaf_iff _
      ((isSheaf_iff_isSheaf_of_type J _).mp (sheafTuple A.obj.carrier (s :: Γ)).cond)).mp P.isSheaf
    refine J.superset_covering ?_ hQ
    intro V g hg
    change (sheafTuple A.obj.carrier (s :: Γ)).val.map g.op
      (Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) y x) ∈ P.carrier.obj (op V)
    rw [tuple_restrict_cons, hs.valid_glue hyc g hg]
    exact hy V g hg
  exact ⟨y, hyp, fun z hz => term_graph_unique A t U x hz hyp⟩

/-- The totality derivation gives a functional graph over the whole argument sheaf. -/
theorem total_graph (i : Interpretation S T) (A : Models T B) (f : S.signature.Total) (U) (x) :
    ∃! y, Graph i A (.total f) U x y := by
  let t := i.translation.operation (.total f)
  let e := (renameTuple i.onSort A.obj.carrier (S.signature.totalArity f).inputs).val.app U x
  have hd : e ∈ (A.obj.interpretFormula t.defined).carrier.obj U :=
    derived_law A (i.total f) U (SheafPredicate.mem_truth U e)
  exact term_graph_exists_unique A t U e hd

/-- The distinguished quantity also has a provably total graph. -/
theorem quantity_graph (i : Interpretation S T) (A : Models T B) (q : S.signature.Quantity) (U) (x) :
    ∃! y, Graph i A (.quantity q) U x y := by
  let t := i.translation.operation (.quantity q)
  let e := (renameTuple i.onSort A.obj.carrier (S.signature.quantityArity q).inputs).val.app U x
  have hd : e ∈ (A.obj.interpretFormula t.defined).carrier.obj U :=
    derived_law A (i.quantity q) U (SheafPredicate.mem_truth U e)
  exact term_graph_exists_unique A t U e hd

/-- Both domain derivations identify the precise domain of the translated partial graph. -/
theorem partial_graph (i : Interpretation S T) (A : Models T B) (p : S.signature.Partial) (U) (x) :
    x ∈ (predicate i A (i.translation.partialDomain p)).carrier.obj U ↔
      ∃! y, Graph i A (.partialOp p) U x y := by
  let t := i.translation.operation (.partialOp p)
  let e := (renameTuple i.onSort A.obj.carrier (S.signature.partialArity p).inputs).val.app U x
  constructor
  · intro hx
    exact term_graph_exists_unique A t U e (derived_law A (i.partialDefined p) U hx)
  · intro hx
    have hd : e ∈ (A.obj.interpretFormula t.defined).carrier.obj U := by
      rw [t.defined_eq_ex_graph]
      apply (Subfunctor.le_sheafify (Scheme.zariskiTopology.over B) _ ) U
      obtain ⟨y, hy, _⟩ := hx
      exact ⟨⟨Assignment.cons y e, hy⟩, rfl⟩
    exact derived_law A (i.definedPartial p) U hd

/-- Evaluate the written primitive translations; only choices of unique graph values occur. -/
def structurePullback (i : Interpretation S T) (A : Models T B) :
    SheafStructure S.signature (Scheme.zariskiTopology.over B) where
  carrier := A.obj.carrier ∘ i.onSort
  total f := ⟨{app := fun U => ↾fun x => (total_graph i A f U x).exists.choose,
               naturality := by
                 intro U V g
                 ext x
                 symm
                 exact (total_graph i A f V
                   ((sheafTuple (A.obj.carrier ∘ i.onSort) (S.signature.totalArity f).inputs).val.map g x)).unique
                   (graph_restrict i A (.total f) g (total_graph i A f U x).exists.choose_spec)
                   (total_graph i A f V
                     ((sheafTuple (A.obj.carrier ∘ i.onSort) (S.signature.totalArity f).inputs).val.map g x)).exists.choose_spec}⟩
  quantity q := ⟨{app := fun U => ↾fun x => (quantity_graph i A q U x).exists.choose,
                  naturality := by
                    intro U V g
                    ext x
                    symm
                    exact (quantity_graph i A q V
                      ((sheafTuple (A.obj.carrier ∘ i.onSort) (S.signature.quantityArity q).inputs).val.map g x)).unique
                      (graph_restrict i A (.quantity q) g (quantity_graph i A q U x).exists.choose_spec)
                      (quantity_graph i A q V
                        ((sheafTuple (A.obj.carrier ∘ i.onSort) (S.signature.quantityArity q).inputs).val.map g x)).exists.choose_spec}⟩
  relation r := predicate i A (i.translation.relation r)
  partialDomain p := predicate i A (i.translation.partialDomain p)
  partialValue p := ⟨{app := fun U => ↾fun x =>
                        ((partial_graph i A p U x.val).mp x.property).exists.choose,
                      naturality := by
                        intro U V g
                        ext x
                        let x' := (predicate i A (i.translation.partialDomain p)).toSheaf.val.map g x
                        symm
                        exact ((partial_graph i A p V x'.val).mp x'.property).unique
                          (graph_restrict i A (.partialOp p) g
                            ((partial_graph i A p U x.val).mp x.property).exists.choose_spec)
                          ((partial_graph i A p V x'.val).mp x'.property).exists.choose_spec}⟩

/-- API comparing primitive graph sections with their translated term graph. -/
private theorem pullback_graph_iff (i : Interpretation S T) (A : Models T B)
    (op : Operation S.signature) (U : (Over B)ᵒᵖ)
    (x : (sheafTuple (A.obj.carrier ∘ i.onSort) op.arity.inputs).val.obj U)
    (y : (A.obj.carrier (i.onSort op.arity.output)).val.obj U) :
    ((structurePullback i A).sections U).Graph op x y ↔ Graph i A op U x y := by
  cases op with
  | total f =>
    rw [Structure.graph_total_iff]
    exact ⟨fun h => h ▸ (total_graph i A f U x).exists.choose_spec,
      fun h => (total_graph i A f U x).unique (total_graph i A f U x).exists.choose_spec h⟩
  | quantity q =>
    rw [Structure.graph_quantity_iff]
    exact ⟨fun h => h ▸ (quantity_graph i A q U x).exists.choose_spec,
      fun h => (quantity_graph i A q U x).unique (quantity_graph i A q U x).exists.choose_spec h⟩
  | partialOp p =>
    rw [Structure.graph_partial_iff]
    constructor
    · rintro ⟨hd, he⟩
      exact he ▸ ((partial_graph i A p U x).mp hd).exists.choose_spec
    · intro hg
      have hd := (partial_graph i A p U x).mpr
        ⟨y, hg, fun z hz => term_graph_unique A (i.translation.operation (.partialOp p)) U
          ((renameTuple i.onSort A.obj.carrier (S.signature.partialArity p).inputs).val.app U x) hz hg⟩
      exact ⟨hd, ((partial_graph i A p U x).mp hd).unique
        ((partial_graph i A p U x).mp hd).exists.choose_spec hg⟩

/-- Setting 7.1 copying substitution base case. Reindex the input tuple along the interpretation to
test a pulled atom by its translated formula. -/
private theorem pullback_atomic_iff (i : Interpretation S T) (A : Models T B)
    {Γ : List S.signature.SortType} (p : Atomic S.signature Γ)
    (U : (Over B)ᵒᵖ) (a : Assignment (fun s => (A.obj.carrier (i.onSort s)).val.obj U) Γ) :
    a ∈ ((structurePullback i A).interpretAtom p).carrier.obj U ↔
      (renameTuple i.onSort A.obj.carrier Γ).val.app U a ∈
        (A.obj.interpretFormula (i.translation.atomic p)).carrier.obj U := by
  rw [SheafStructure.mem_interpretAtom_iff_sections]
  cases p with
  | eq x y =>
    change (a x = a y) ↔
      (a.mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort) (x.mapSorts i.onSort) =
        (a.mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort) (y.mapSorts i.onSort)
    rw [Assignment.mapSorts_apply, Assignment.mapSorts_apply]
  | rel r vars =>
    rw [Atomic.holds_rel, Translation.atomic_rel, mem_formula_rename]
    change (a.pull vars).mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort ∈
        (A.obj.interpretFormula (i.translation.relation r)).carrier.obj U ↔
      (a.mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort).pull (vars.mapSorts i.onSort) ∈
        (A.obj.interpretFormula (i.translation.relation r)).carrier.obj U
    rw [Assignment.mapSorts_pull]
  | domain p vars =>
    rw [Atomic.holds_domain, Translation.atomic_domain, mem_formula_rename]
    change (a.pull vars).mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort ∈
        (A.obj.interpretFormula (i.translation.partialDomain p)).carrier.obj U ↔
      (a.mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort).pull (vars.mapSorts i.onSort) ∈
        (A.obj.interpretFormula (i.translation.partialDomain p)).carrier.obj U
    rw [Assignment.mapSorts_pull]
  | graph op vars y =>
    rw [Atomic.holds_graph, pullback_graph_iff, Translation.atomic_graph, mem_formula_rename]
    have same : (a.mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort).pull
        (Renaming.cons (y.mapSorts i.onSort) (vars.mapSorts i.onSort)) =
        Assignment.cons (X := fun s => (A.obj.carrier s).val.obj U)
          (s := i.onSort op.arity.output) (a y) ((a.pull vars).mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort) := by
      apply Assignment.ext
      intro s v
      cases v with
      | here => exact Assignment.mapSorts_apply (X := fun s => (A.obj.carrier s).val.obj U) i.onSort a y
      | there v =>
        exact congrArg (fun b => b.get v) (Assignment.mapSorts_pull (X := fun s => (A.obj.carrier s).val.obj U) i.onSort a vars)
    change Assignment.cons (X := fun s => (A.obj.carrier s).val.obj U) (a y) ((a.pull vars).mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort) ∈ _ ↔
      (a.mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort).pull
        (Renaming.cons (y.mapSorts i.onSort) (vars.mapSorts i.onSort)) ∈ _
    rw [same]

/-- Retyping is a bijection on positions even when the sort map merges sorts. -/
private theorem tuple_surjective {K L : Type u} (g : K → L) (A : L → ZariskiSheaf B)
    (Γ : List K) (U : (Over B)ᵒᵖ) : Function.Surjective ((renameTuple g A Γ).val.app U) := by
  intro a
  let pre : Assignment (fun k => (A (g k)).val.obj U) Γ := ⟨fun v => a.get (v.mapSorts g)⟩
  refine ⟨pre, ?_⟩
  apply Assignment.ext_mapSorts g
  intro s v
  exact Assignment.mapSorts_apply (X := fun t => (A t).val.obj U) g pre v

/-- Setting 7.1 copying substitution lemma. Induction extends the atomic calculation to positive
formulas with local witnesses, enabling pullback of Laws. -/
private theorem pullback_formula_iff (i : Interpretation S T) (A : Models T B)
    {Γ : List S.signature.SortType} (p : Formula S.signature Γ)
    (U : (Over B)ᵒᵖ) (a : (sheafTuple (A.obj.carrier ∘ i.onSort) Γ).val.obj U) :
    a ∈ ((structurePullback i A).interpretFormula p).carrier.obj U ↔
      (renameTuple i.onSort A.obj.carrier Γ).val.app U a ∈
        (A.obj.interpretFormula (i.translation.formula p)).carrier.obj U := by
  induction p generalizing U with
  | atom p => exact pullback_atomic_iff i A p U a
  | truth => exact ⟨fun _ => SheafPredicate.mem_truth _ _, fun _ => SheafPredicate.mem_truth _ _⟩
  | falsehood => rfl
  | conj p q hp hq => exact and_congr (hp U a) (hq U a)
  | disj p q hp hq =>
    simp only [Translation.formula_disj, SheafStructure.interpretFormula, SheafPredicate.mem_disj_iff]
    have hs :
        (((structurePullback i A).interpretFormula p).carrier ⊔
          ((structurePullback i A).interpretFormula q).carrier).sieveOfSection a =
        ((A.obj.interpretFormula (i.translation.formula p)).carrier ⊔
          (A.obj.interpretFormula (i.translation.formula q)).carrier).sieveOfSection
            ((renameTuple i.onSort A.obj.carrier _).val.app U a) := by
      ext V g
      have hn := FunctorToTypes.naturality _ _ (renameTuple i.onSort A.obj.carrier _).val g.op a
      change (_ ∨ _) ↔ (_ ∨ _)
      rw [← hn]
      exact or_congr (hp (op V) ((sheafTuple _ _).val.map g.op a))
        (hq (op V) ((sheafTuple _ _).val.map g.op a))
    rw [hs]
  | @ex Γ s p ih =>
    simp only [Translation.formula_ex, SheafStructure.interpretFormula, SheafPredicate.mem_existsAlong_iff]
    have hs :
        (Subfunctor.range
          (((structurePullback i A).interpretFormula p).carrier.ι ≫
            (sheafTupleRename _ (fun v => Var.there (t := s) v)).val)).sieveOfSection a =
        (Subfunctor.range
          ((A.obj.interpretFormula (i.translation.formula p)).carrier.ι ≫
            (sheafTupleRename _ (fun v => Var.there (t := i.onSort s) v)).val)).sieveOfSection
              ((renameTuple i.onSort A.obj.carrier Γ).val.app U a) := by
      ext V g
      constructor
      · rintro ⟨⟨b, hb⟩, he⟩
        refine ⟨⟨(renameTuple i.onSort A.obj.carrier (s :: Γ)).val.app (op V) b,
          (ih (op V) b).mp hb⟩, ?_⟩
        change b.tail = (sheafTuple _ Γ).val.map g.op a at he
        change (b.mapSorts (X := fun t => (A.obj.carrier t).val.obj (op V)) i.onSort).tail =
          (sheafTuple _ (Γ.map i.onSort)).val.map g.op (a.mapSorts (X := fun t => (A.obj.carrier t).val.obj U) i.onSort)
        have ht := congrArg Assignment.tail
          (Assignment.mapSorts_cons (X := fun t => (A.obj.carrier t).val.obj (op V))
            i.onSort b.head b.tail)
        have ht' : (b.mapSorts (X := fun t => (A.obj.carrier t).val.obj (op V)) i.onSort).tail =
            b.tail.mapSorts (X := fun t => (A.obj.carrier t).val.obj (op V)) i.onSort := by
          simpa only [Assignment.cons_head_tail] using ht
        exact ht'.trans ((congrArg
          (fun c => c.mapSorts (X := fun t => (A.obj.carrier t).val.obj (op V)) i.onSort) he).trans
            (FunctorToTypes.naturality _ _ (renameTuple i.onSort A.obj.carrier Γ).val g.op a))
      · rintro ⟨⟨b, hb⟩, he⟩
        obtain ⟨c, rfl⟩ := tuple_surjective i.onSort A.obj.carrier (s :: Γ) (op V) b
        refine ⟨⟨c, (ih (op V) c).mpr hb⟩, ?_⟩
        apply Assignment.ext
        intro t v
        have het := congrArg (fun e => e.get (v.mapSorts i.onSort)) he
        change ((c.mapSorts (X := fun t => (A.obj.carrier t).val.obj (op V)) i.onSort).tail).get
          (v.mapSorts i.onSort) =
          ((sheafTuple A.obj.carrier (Γ.map i.onSort)).val.map g.op
            ((renameTuple i.onSort A.obj.carrier Γ).val.app U a)).get (v.mapSorts i.onSort) at het
        have hn := FunctorToTypes.naturality _ _
          (renameTuple i.onSort A.obj.carrier Γ).val g.op a
        have he' := congrArg (fun e => e.get (v.mapSorts i.onSort)) hn
        exact (Assignment.mapSorts_apply
          (X := fun t => (A.obj.carrier t).val.obj (op V)) i.onSort c (.there v)).symm.trans
            (het.trans (he'.symm.trans
              (Assignment.mapSorts_apply (X := fun t => (A.obj.carrier t).val.obj (op V))
                i.onSort ((sheafTuple (A.obj.carrier ∘ i.onSort) Γ).val.map g.op a) v)))
    rw [hs]

/-- Setting 7.1 predicate helper. Equality of the underlying subpresheaves also identifies their
locality proofs when comparing translated structures. -/
private theorem predicate_ext {C : Type v} [Category.{w} C]
    {J : GrothendieckTopology C} {F : Sheaf J (Type u)} {P Q : SheafPredicate F}
    (h : P.carrier = Q.carrier) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

/-- API reconstructing the actual primitive sheaf structure from all formula memberships. -/
private theorem structure_eq_of_formula_iff
    {C : Type v} [Category.{w} C] {J : GrothendieckTopology C} {sig : Signature.{u}}
    {A D : SheafStructure sig J} (hc : A.carrier = D.carrier)
    (h : ∀ {Γ : List sig.SortType} (p : Formula sig Γ) (U : Cᵒᵖ)
      (a : (sheafTuple A.carrier Γ).val.obj U),
      a ∈ (A.interpretFormula p).carrier.obj U ↔
        cast (congrArg (fun X => (sheafTuple X Γ).val.obj U) hc) a ∈
          (D.interpretFormula p).carrier.obj U) : A = D := by
  rcases A with ⟨X, aTotal, aRel, aDom, aPart, aQuant⟩
  rcases D with ⟨Y, dTotal, dRel, dDom, dPart, dQuant⟩
  cases hc
  let A : SheafStructure sig J := ⟨X, aTotal, aRel, aDom, aPart, aQuant⟩
  let D : SheafStructure sig J := ⟨X, dTotal, dRel, dDom, dPart, dQuant⟩
  have hr : aRel = dRel := by
    funext r
    apply predicate_ext
    ext U a
    exact h (.atom (.rel r (fun v => v))) U a
  have hd : aDom = dDom := by
    funext p
    apply predicate_ext
    ext U a
    exact h (.atom (.domain p (fun v => v))) U a
  have hg (o : Operation sig) (U : Cᵒᵖ)
      (x : (sheafTuple X o.arity.inputs).val.obj U)
      (y : (X o.arity.output).val.obj U) :
      (A.sections U).Graph o x y ↔ (D.sections U).Graph o x y := by
    have hh := h (.atom (.graph o (fun v => .there v) .here)) U
      (Assignment.cons (X := fun s => (X s).val.obj U) y x)
    change _ ∈ (A.interpretAtom (.graph o (fun v => .there v) .here)).carrier.obj U ↔
      _ ∈ (D.interpretAtom (.graph o (fun v => .there v) .here)).carrier.obj U at hh
    rw [SheafStructure.mem_interpretAtom_iff_sections,
      SheafStructure.mem_interpretAtom_iff_sections] at hh
    simpa only [SheafStructure.interpretFormula, SheafStructure.mem_interpretAtom_iff_sections,
      Atomic.holds_graph, Assignment.pull_cons_there, Assignment.pull_id,
      Assignment.cons_here, cast_eq] using hh
  have ht : aTotal = dTotal := by
    funext f
    ext U x
    exact (((D.sections U).graph_total_iff f x _).mp
      ((hg (.total f) U x _).mp (((A.sections U).graph_total_iff f x _).mpr rfl))).symm
  have hq : aQuant = dQuant := by
    funext q
    ext U x
    exact (((D.sections U).graph_quantity_iff q x _).mp
      ((hg (.quantity q) U x _).mp (((A.sections U).graph_quantity_iff q x _).mpr rfl))).symm
  cases hr
  cases hd
  have hp : aPart = dPart := by
    funext p
    ext U x
    have ha := ((A.sections U).graph_partial_iff p x.val _).mpr ⟨x.property, rfl⟩
    obtain ⟨_, he⟩ := ((D.sections U).graph_partial_iff p x.val _).mp
      ((hg (.partialOp p) U x.val _).mp ha)
    exact he.symm
  cases ht
  cases hq
  cases hp
  rfl

/-- Native models regarded as globally split objects of the actual copying fiber. -/
private def constantModel (M : Model T) (B : Scheme.{u}) : Models T B :=
  ⟨constantStructure B M.obj, isZariskiSplit_constant T M,
    fun l => constantStructure_holdsLaw M.obj (T.law l) (M.property l)⟩

/-- Formula comparison with the original native reduct on a constant chart. -/
private theorem pullback_constant (i : Interpretation S T) (M : Model T) (B : Scheme.{u}) :
    structurePullback i (constantModel M B) = constantStructure B (i.pullback.obj M).obj := by
  refine structure_eq_of_formula_iff
    (A := structurePullback i (constantModel M B))
    (D := constantStructure B (i.pullback.obj M).obj) rfl ?_
  intro Γ p U a
  simp only [cast_eq]
  rw [pullback_formula_iff]
  change (renameTuple i.onSort (constantStructure B M.obj).carrier Γ).val.app U a ∈
      ((constantStructure B M.obj).interpretFormula (i.translation.formula p)).carrier.obj U ↔
    a ∈ ((constantStructure B (i.pullback.obj M).obj).interpretFormula p).carrier.obj U
  rw [mem_constantFormula_iff, mem_constantFormula_iff]
  apply forall_congr'
  intro z
  have ht : nativeAssignmentAt M.obj
      ((renameTuple i.onSort (constantStructure B M.obj).carrier Γ).val.app U a) z =
      (nativeAssignmentAt (i.pullback.obj M).obj a z).mapSorts (X := M.obj.carrier) i.onSort := by
    apply Assignment.ext_mapSorts i.onSort
    intro s v
    rw [Assignment.mapSorts_apply]
    exact congrArg
      (fun b : LocallyConstant U.unop.left (M.obj.carrier (i.onSort s)) => b z)
      (Assignment.mapSorts_apply
        (X := fun t => LocallyConstant U.unop.left (M.obj.carrier t)) i.onSort a v)
  rw [ht]
  exact (i.pullback_formula_iff M.obj M.property p _).symm

/-- Formula comparison with coefficient restriction, before imposing source model Laws. -/
private theorem pullback_restrict (i : Interpretation S T) (f : B' ⟶ B) (A : Models T B) :
    restrictStructure f (structurePullback i A) =
      structurePullback i ((restrictCopyingCoefficients T f).obj A) := by
  refine structure_eq_of_formula_iff
    (A := restrictStructure f (structurePullback i A))
    (D := structurePullback i ((restrictCopyingCoefficients T f).obj A)) rfl ?_
  intro Γ p U a
  simp only [cast_eq]
  rw [mem_restrictFormula_iff, pullback_formula_iff, pullback_formula_iff]
  exact (mem_restrictFormula_iff f A.obj (i.translation.formula p) U.unop _).symm

/-- API pulling back preserving maps before source model membership is established. -/
private def prePullback (i : Interpretation S T) (B : Scheme.{u}) :
    Models T B ⥤ SheafStructure S.signature (Scheme.zariskiTopology.over B) where
  obj A := structurePullback i A
  map f := {
    onSort := fun s => f.hom.onSort (i.onSort s)
    preservesTotal := by
      intro op
      ext U x
      exact (total_graph i _ op U _).unique
        (graph_map i f (.total op) U (total_graph i _ op U x).exists.choose_spec)
        (total_graph i _ op U _).exists.choose_spec
    preservesRelation := by
      intro r U x hx
      exact predicate_map i f (i.translation.relation r) U hx
    preservesDomain := by
      intro p U x hx
      exact predicate_map i f (i.translation.partialDomain p) U hx
    preservesPartial := by
      intro p
      ext U x
      let x' := (sheafTupleMap (fun s => f.hom.onSort (i.onSort s))
        (S.signature.partialArity p).inputs).val.app U x.val
      have hd := predicate_map i f (i.translation.partialDomain p) U x.property
      exact ((partial_graph i _ p U x').mp hd).unique
        (graph_map i f (.partialOp p) U
          ((partial_graph i _ p U x.val).mp x.property).exists.choose_spec)
        ((partial_graph i _ p U x').mp hd).exists.choose_spec
    preservesQuantity := by
      intro op
      ext U x
      exact (quantity_graph i _ op U _).unique
        (graph_map i f (.quantity op) U (quantity_graph i _ op U x).exists.choose_spec)
        (quantity_graph i _ op U _).exists.choose_spec }
  map_id := fun _ => SheafStructure.Hom.ext rfl
  map_comp := fun _ _ => SheafStructure.Hom.ext rfl

/-- The original cover splits the new structure by the native reduct on each piece. -/
theorem split_on_original_cover (i : Interpretation S T) (A : Models T B)
    (C : Scheme.OpenCover.{u,u} B) (M : ∀ _j : C.I₀, Model T)
    (charts : ∀ j, Nonempty (restrictStructure (C.f j) A.obj ≅ constantStructure (C.X j) (M j).obj)) :
    ∀ j, Nonempty (restrictStructure (C.f j) (structurePullback i A) ≅
      constantStructure (C.X j) ((i.pullback.obj (M j)).obj)) := by
  intro j
  obtain ⟨e⟩ := charts j
  let A' := (restrictCopyingCoefficients T (C.f j)).obj A
  let M' := constantModel (M j) (C.X j)
  let e' : A' ≅ M' := (zariskiCopyingProperty T (C.X j)).isoMk e
  exact ⟨eqToIso (pullback_restrict i (C.f j) A) ≪≫
    (prePullback i (C.X j)).mapIso e' ≪≫ eqToIso (pullback_constant i (M j) (C.X j))⟩

/-- Theorem 4.12 transfers the positive translated Laws from the split charts. -/
theorem pullback_property (i : Interpretation S T) (A : Models T B) :
    zariskiCopyingProperty S B (structurePullback i A) := by
  constructor
  · obtain ⟨C, split⟩ := A.property.1
    choose M charts using split
    exact ⟨C, fun j => ⟨i.pullback.obj (M j), split_on_original_cover i A C M charts j⟩⟩
  · intro l U a ha
    apply (pullback_formula_iff i A (S.law l).conclusion U a).mpr
    exact derived_law A (i.preserves l) U
      ((pullback_formula_iff i A (S.law l).input U a).mp ha)

/-- Reindex every preserving sheaf morphism, including the noninvertible ones. -/
def pullback (i : Interpretation S T) (B : Scheme.{u}) : Models T B ⥤ Models S B where
  obj A := ⟨structurePullback i A, pullback_property i A⟩
  map f := ObjectProperty.homMk {
    onSort := fun s => f.hom.onSort (i.onSort s)
    preservesTotal := ((prePullback i B).map f).preservesTotal
    preservesRelation := ((prePullback i B).map f).preservesRelation
    preservesDomain := ((prePullback i B).map f).preservesDomain
    preservesPartial := ((prePullback i B).map f).preservesPartial
    preservesQuantity := ((prePullback i B).map f).preservesQuantity }
  map_id := fun _ => ObjectProperty.hom_ext _ (SheafStructure.Hom.ext rfl)
  map_comp := fun _ _ => ObjectProperty.hom_ext _ (SheafStructure.Hom.ext rfl)

/-- API transporting mutually derivable formulas through the original locally split charts. -/
private theorem equivalent_formula (A : Models T B) {Γ : List T.signature.SortType}
    {p q : Formula T.signature Γ} (h : Derivation.Equivalent T p q)
    (U : (Over B)ᵒᵖ) (a : (sheafTuple A.obj.carrier Γ).val.obj U) :
    a ∈ (A.obj.interpretFormula p).carrier.obj U ↔
      a ∈ (A.obj.interpretFormula q).carrier.obj U :=
  ⟨fun ha => derived_law A h.forward.some U ha,
    fun ha => derived_law A h.backward.some U ha⟩

/-- Setting 7.1 carrier rule. Projecting a model equality to one sort computes the transport used by
strict pullback comparisons. -/
private theorem model_eqToHom_onSort {A D : Models T B} (h : A = D)
    (s : T.signature.SortType) :
    (eqToHom h).hom.onSort s = eqToHom (congrArg (fun M : Models T B => M.obj.carrier s) h) := by
  cases h
  rfl

/-- Establish the object part of the copying theory unit by interpreting the
derivable identity-formula comparison and cancelling the ordered-context transport. -/
private theorem identity_obj (A : Models S B) :
    (pullback (Interpretation.identity S) B).obj A = A := by
  apply ObjectProperty.FullSubcategory.ext
  refine structure_eq_of_formula_iff
    (A := ((pullback (Interpretation.identity S) B).obj A).obj) (D := A.obj) rfl ?_
  intro Γ p U a
  simp only [cast_eq]
  refine (pullback_formula_iff (Interpretation.identity S) A p U a).trans ?_
  refine (equivalent_formula A (Translation.identityFormula_cast_equivalent p) U _).trans ?_
  rw [Formula.castContext_eq_rename, mem_formula_rename]
  have ht : (a.mapSorts (X := fun t => (A.obj.carrier t).val.obj U) id).pull (Renaming.castContext (List.map_id Γ).symm) = a :=
    Assignment.mapSorts_id_pull a
  rw [tuple_rename_apply, tuple_retype_apply]
  change (a.mapSorts (X := fun t => (A.obj.carrier t).val.obj U) id).pull
    (Renaming.castContext (List.map_id Γ).symm) ∈ (A.obj.interpretFormula p).carrier.obj U ↔
    a ∈ (A.obj.interpretFormula p).carrier.obj U
  rw [ht]

/-- Pullback along the identity copying interpretation is the identity functor. -/
theorem pullback_identity (B : Scheme.{u}) :
    pullback (Interpretation.identity S) B = 𝟭 _ := by
  refine CategoryTheory.Functor.ext identity_obj ?_
  intro A D h
  apply ObjectProperty.hom_ext
  apply SheafStructure.Hom.ext
  funext s
  change h.hom.onSort s = (eqToHom (identity_obj A)).hom.onSort s ≫
    h.hom.onSort s ≫ (eqToHom (identity_obj D).symm).hom.onSort s
  simp only [model_eqToHom_onSort, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Establish the object part of copying pullback composition from the derivable
comparison of composite formulas, aligning the twice-reindexed assignments with their ordered context. -/
private theorem composition_obj (i : Interpretation S T) (j : Interpretation T W)
    (A : Models W B) :
    (pullback j B ⋙ pullback i B).obj A = (pullback (j.comp i) B).obj A := by
  apply ObjectProperty.FullSubcategory.ext
  refine structure_eq_of_formula_iff
    (A := ((pullback j B ⋙ pullback i B).obj A).obj)
    (D := ((pullback (j.comp i) B).obj A).obj) rfl ?_
  intro Γ p U a
  simp only [cast_eq]
  have first := pullback_formula_iff i ((pullback j B).obj A) p U a
  have second := pullback_formula_iff j A (i.translation.formula p) U
    ((renameTuple i.onSort _ Γ).val.app U a)
  have combined := equivalent_formula A (j.translation.comp_formula_equivalent i.translation p) U
    ((renameTuple (j.onSort ∘ i.onSort) A.obj.carrier Γ).val.app U a)
  rw [Formula.castContext_eq_rename, mem_formula_rename] at combined
  have ht : (a.mapSorts (X := fun t => (A.obj.carrier t).val.obj U) (j.onSort ∘ i.onSort)).pull
      (Renaming.castContext (List.map_map (f := i.onSort) (g := j.onSort) (l := Γ))) =
      (a.mapSorts (X := fun t => (A.obj.carrier (j.onSort t)).val.obj U) i.onSort).mapSorts
        (X := fun t => (A.obj.carrier t).val.obj U) j.onSort :=
    Assignment.mapSorts_comp_pull (Y := fun t => (A.obj.carrier t).val.obj U) i.onSort j.onSort a
  change _ ↔ (a.mapSorts (X := fun t => (A.obj.carrier t).val.obj U) (j.onSort ∘ i.onSort)).pull
    (Renaming.castContext (List.map_map (f := i.onSort) (g := j.onSort) (l := Γ))) ∈ _ at combined
  rw [ht] at combined
  exact (first.trans second).trans
    (combined.symm.trans (pullback_formula_iff (j.comp i) A p U a).symm)

/-- Pullback along a composite copying interpretation is the composite of its pullbacks in reverse order. -/
theorem pullback_composition (i : Interpretation S T) (j : Interpretation T W) :
    pullback j B ⋙ pullback i B = pullback (j.comp i) B := by
  refine CategoryTheory.Functor.ext (composition_obj i j) ?_
  intro A D h
  apply ObjectProperty.hom_ext
  apply SheafStructure.Hom.ext
  funext s
  change h.hom.onSort (j.onSort (i.onSort s)) =
    (eqToHom (composition_obj i j A)).hom.onSort s ≫
      h.hom.onSort (j.onSort (i.onSort s)) ≫ (eqToHom (composition_obj i j D).symm).hom.onSort s
  simp only [model_eqToHom_onSort, eqToHom_refl, Category.id_comp]
  exact (Category.comp_id _).symm

/-- Equivalent copying interpretations induce equal pullback functors. -/
theorem pullback_equivalent (i j : Interpretation S T) (h : i.Equivalent j) :
    pullback i B = pullback j B := by
  rcases i with ⟨f, a, atot, aq, ad, ap, ah⟩
  rcases j with ⟨g, b, btot, bq, bd, bp, bh⟩
  obtain ⟨sorts, ht⟩ := h
  change f = g at sorts
  subst g
  let l : Interpretation S T := ⟨f, a, atot, aq, ad, ap, ah⟩
  let r : Interpretation S T := ⟨f, b, btot, bq, bd, bp, bh⟩
  have objects (A : Models T B) : (pullback l B).obj A = (pullback r B).obj A := by
    apply ObjectProperty.FullSubcategory.ext
    refine structure_eq_of_formula_iff
      (A := ((pullback l B).obj A).obj) (D := ((pullback r B).obj A).obj) rfl ?_
    intro Γ p U x
    simp only [cast_eq]
    exact (pullback_formula_iff l A p U x).trans
      ((equivalent_formula A (ht.formula p) U _).trans (pullback_formula_iff r A p U x).symm)
  refine CategoryTheory.Functor.ext objects ?_
  intro M N m
  apply ObjectProperty.hom_ext
  apply SheafStructure.Hom.ext
  funext s
  change m.hom.onSort (f s) = (eqToHom (objects M)).hom.onSort s ≫
    m.hom.onSort (f s) ≫ (eqToHom (objects N).symm).hom.onSort s
  simp only [model_eqToHom_onSort, eqToHom_refl, Category.id_comp]
  exact (Category.comp_id _).symm


/-- Actual copying pullback along typed primitive names is the whole native
named reduct, including its relation, partial domain, and partial value data. -/
theorem named_pullback_reduct {K : Signature.{u}}
    (n : SignatureNames K T.signature) (A : Models T B) :
    ((pullback (n.toInterpretation (T := T)) B).obj A).obj =
      restrictDeclarations n A.obj := by
  refine structure_eq_of_formula_iff rfl ?_
  intro Γ p U a
  simp only [cast_eq]
  have h := n.formulaComparison (T := T) p
  exact (pullback_formula_iff (n.toInterpretation (T := T)) A p U a).trans
    ((equivalent_formula A ⟨⟨h.1⟩, ⟨h.2⟩⟩ U _).trans
      (restrictDeclarations_formula_iff n A.obj p U a).symm)

/-- The action on equivalence classes of interpretations of Part I. -/
def quotientPullback (i : S ⟶ T) (B : Scheme.{u}) : Models T B ⥤ Models S B :=
  Quotient.liftOn i (fun j => pullback j B) (fun _ _ h => pullback_equivalent _ _ h)

/-- Changing the base scheme commutes with pullback along a copying interpretation. -/
theorem coefficient_square (i : Interpretation S T) (f : B' ⟶ B) :
    pullback i B ⋙ restrictCopyingCoefficients S f =
      restrictCopyingCoefficients T f ⋙ pullback i B' := by
  let objects (A : Models T B) :
      (pullback i B ⋙ restrictCopyingCoefficients S f).obj A =
        (restrictCopyingCoefficients T f ⋙ pullback i B').obj A :=
    ObjectProperty.FullSubcategory.ext (pullback_restrict i f A)
  refine CategoryTheory.Functor.ext objects ?_
  intro M N m
  apply ObjectProperty.hom_ext
  apply SheafStructure.Hom.ext
  funext s
  change (restrictStructureMap f m.hom).onSort (i.onSort s) =
    (eqToHom (objects M)).hom.onSort s ≫ (restrictStructureMap f m.hom).onSort (i.onSort s) ≫
      (eqToHom (objects N).symm).hom.onSort s
  simp only [model_eqToHom_onSort, eqToHom_refl, Category.id_comp]
  exact (Category.comp_id _).symm


/-- Coefficient change and translated evaluation agree by the identity on the carrier sheaves. -/
def interchange (i : Interpretation S T) (f : B' ⟶ B) :
    pullback i B ⋙ restrictCopyingCoefficients S f ≅
      restrictCopyingCoefficients T f ⋙ pullback i B' := eqToIso (coefficient_square i f)

/-- Remove a context-equality pullback up to heterogeneous equality.
This keeps the copying context square independent of the chosen proof that its lists agree. -/
private theorem assignment_context_heq {K : Type u} {Y : K → Type u} {Γ Δ : List K}
    (h : Γ = Δ) (a : Assignment Y Δ) : HEq (a.pull (Renaming.castContext h)) a := by
  subst Δ
  exact heq_of_eq (Assignment.ext fun _ => rfl)

/-- Carry compatible assignments through equal sort maps, allowing their dependent
types to differ before transport. This compares the tuple maps in the copying context square. -/
private theorem assignment_map_heq {K L : Type u} (Y : L → Type u) {Γ : List K}
    {f g : K → L} (e : f = g) (a : Assignment (Y ∘ f) Γ) (b : Assignment (Y ∘ g) Γ)
    (h : HEq a b) : HEq (Assignment.mapSorts (X := Y) f a) (Assignment.mapSorts (X := Y) g b) := by
  subst g
  cases eq_of_heq h
  rfl

/-- Compare assignments reindexed through two factorizations of the same sort map.
The equality of composite maps supplies precisely the context transport used by the copying context square. -/
private theorem assignment_double_map_heq {K L L' N : Type u} (Y : N → Type u) {Γ : List K}
    (f : K → L) (g : L → N) (f' : K → L') (g' : L' → N) (e : g ∘ f = g' ∘ f')
    (a : Assignment (Y ∘ g ∘ f) Γ) (b : Assignment (Y ∘ g' ∘ f') Γ) (h : HEq a b) :
    HEq (Assignment.mapSorts (X := Y) g (Assignment.mapSorts (X := Y ∘ g) f a))
      (Assignment.mapSorts (X := Y) g' (Assignment.mapSorts (X := Y ∘ g') f' b)) := by
  have left := Assignment.mapSorts_comp_pull (Y := Y) f g a
  have right := Assignment.mapSorts_comp_pull (Y := Y) f' g' b
  exact (heq_of_eq left.symm).trans ((assignment_context_heq _ _).trans
    ((assignment_map_heq Y e a b h).trans ((assignment_context_heq _ _).symm.trans (heq_of_eq right))))

/-- Transfer interpreted formula membership across matching context, formula, and
tuple transports. This closes the object comparison for supported copying restrictions. -/
private theorem context_formula_mem {sig : Signature.{u}}
    (A : SheafStructure sig (Scheme.zariskiTopology.over B)) {Γ Δ : List sig.SortType}
    (hΓ : Γ = Δ) {p : Formula sig Γ} {q : Formula sig Δ} (h : HEq p q)
    (Z : (Over B)ᵒᵖ) {a : (sheafTuple A.carrier Γ).val.obj Z} {b : (sheafTuple A.carrier Δ).val.obj Z}
    (t : HEq a b) :
    a ∈ (A.interpretFormula p).carrier.obj Z ↔ b ∈ (A.interpretFormula q).carrier.obj Z := by
  subst Δ
  cases eq_of_heq h
  cases eq_of_heq t
  rfl

/-- Move a sort-indexed morphism through equality of its sort index.
This supplies the morphism part of the supported copying context square after the objects are identified. -/
private theorem context_arrow_cast {K : Type u} {C : Type v} [Category.{w} C]
    {X Y : K → C} (m : (s : K) → X s ⟶ Y s) {s t : K} (e : s = t) :
    m s = eqToHom (congrArg X e) ≫ m t ≫ eqToHom (congrArg Y e.symm) := by
  subst t
  simp

/-- The copying interpretation commutes with a supported restriction of the written
representative. The compatibility here is purely syntax on retained formulas. -/
theorem context_square {P Q : PrimitivePresentation.{u}}
    {U U' : DeclarationContext P} {V V' : DeclarationContext Q}
    (hU : U' ≤ U) (hV : V' ≤ V)
    (i : Interpretation (DeclarationContext.Selected.theory U) (DeclarationContext.Selected.theory V))
    (i' : Interpretation (DeclarationContext.Selected.theory U') (DeclarationContext.Selected.theory V'))
    (sorts : ∀ s, i.onSort ((DeclarationContext.Selected.namesOfLE hU).onSort s) =
      (DeclarationContext.Selected.namesOfLE hV).onSort (i'.onSort s))
    (retained : ∀ {Γ} (p : Formula (DeclarationContext.Selected.signature U') Γ),
      HEq (i.translation.formula ((DeclarationContext.Selected.namesOfLE hU).formula p))
        ((DeclarationContext.Selected.namesOfLE hV).formula (i'.translation.formula p))) :
    pullback i B ⋙ restrictCopyingPresentation hU B =
      restrictCopyingPresentation hV B ⋙ pullback i' B := by
  let n := DeclarationContext.Selected.namesOfLE hU
  let n' := DeclarationContext.Selected.namesOfLE hV
  have es : i.onSort ∘ n.onSort = n'.onSort ∘ i'.onSort := funext sorts
  let F := pullback i B ⋙ restrictCopyingPresentation hU B
  let G := restrictCopyingPresentation hV B ⋙ pullback i' B
  have obj (M : Models (DeclarationContext.Selected.theory V) B) : F.obj M = G.obj M := by
    apply ObjectProperty.FullSubcategory.ext
    let L := (F.obj M).obj
    let N := (G.obj M).obj
    have hc : L.carrier = N.carrier := congrArg (fun j => M.obj.carrier ∘ j) es
    refine structure_eq_of_formula_iff (A := L) (D := N) hc ?_
    intro Γ p Z a
    let b := cast (congrArg (fun X => (sheafTuple X Γ).val.obj Z) hc) a
    have hΓ : (Γ.map n.onSort).map i.onSort = (Γ.map i'.onSort).map n'.onSort :=
      (List.map_map (f := n.onSort) (g := i.onSort) (l := Γ)).trans
        ((congrArg (fun j => Γ.map j) es).trans
          (List.map_map (f := i'.onSort) (g := n'.onSort) (l := Γ)).symm)
    have htuple := assignment_double_map_heq (fun s => (M.obj.carrier s).val.obj Z)
      n.onSort i.onSort i'.onSort n'.onSort es a b (cast_heq _ _).symm
    have left₁ := restrictDeclarations_formula_iff n (structurePullback i M) p Z a
    have left₂ := pullback_formula_iff i M (n.formula p) Z
      ((renameTuple n.onSort (structurePullback i M).carrier Γ).val.app Z a)
    let M' := (restrictCopyingPresentation hV B).obj M
    have right₁ := pullback_formula_iff i' M' p Z b
    have right₂ := restrictDeclarations_formula_iff n' M.obj (i'.translation.formula p) Z
      ((renameTuple i'.onSort M'.obj.carrier Γ).val.app Z b)
    exact (left₁.trans left₂).trans ((context_formula_mem M.obj hΓ (retained p) Z htuple).trans
      (right₁.trans right₂).symm)
  refine CategoryTheory.Functor.ext (F := F) (G := G) obj ?_
  intro M N m
  apply ObjectProperty.hom_ext _
  apply SheafStructure.Hom.ext
  funext s
  change m.hom.onSort (i.onSort (n.onSort s)) = (eqToHom (obj M)).hom.onSort s ≫
    m.hom.onSort (n'.onSort (i'.onSort s)) ≫ (eqToHom (obj N).symm).hom.onSort s
  rw [model_eqToHom_onSort, model_eqToHom_onSort]
  exact context_arrow_cast m.hom.onSort (sorts s)

/-- Arrange the actual copying coefficient functors and quotient theory pullbacks
into strict rows for Setting 7.1; the previously proved coefficient square supplies interchange. -/
def copyingRows : TheoryRows Scheme.{u}ᵒᵖ Theory.{u}ᵒᵖ where
  coeff T := (copyingCoefficients T.unop).toPseudoFunctor'
  pull R {X Y} i := (quotientPullback i.unop R.unop).toCatHom
  pull_id R X := Cat.ext (pullback_identity (S := X.unop) R.unop)
  pull_comp R {X Y Z} f g := by
    apply Cat.ext
    exact Quotient.inductionOn₂ (motive := fun a b => quotientPullback (a ≫ b) R.unop =
      quotientPullback b R.unop ⋙ quotientPullback a R.unop) g.unop f.unop
      (fun i j => (pullback_composition (B := R.unop) i j).symm)
  square {R S} f {X Y} i := by
    apply Cat.ext
    exact Quotient.inductionOn i.unop (fun j => coefficient_square j f.unop)

/-- Verify the copying coefficient units are natural in theory by using their
strict functor identity laws, enabling the row construction to assemble into a coherent family. -/
theorem copyingUnitNatural (R : Scheme.{u}ᵒᵖ) : copyingRows.UnitNatural R := by
  apply copyingRows.unitOfTransport R
  intro X
  exact ⟨(copyingCoefficients X.unop).map_id R, rfl⟩

/-- Verify copying coefficient compositors are natural in theory using the strict
composition law of coefficient restriction, supplying the second modification needed for assembly. -/
theorem copyingCompNatural {R S U : Scheme.{u}ᵒᵖ} (f : R ⟶ S) (g : S ⟶ U) :
    copyingRows.CompNatural f g := by
  apply copyingRows.compOfTransport f g
  intro X
  exact ⟨(copyingCoefficients X.unop).map_comp f g, rfl⟩

/-- The common coherent family recovers the actual copying fibers, actions and comparisons. -/
theorem bundled :
    ∃ F : CoefficientTheoryFamily Scheme.{u}ᵒᵖ Theory.{u},
      (∀ B T, F.fiber B T = Cat.of (Models T B.unop)) ∧
      (∀ B {S T} (i : Interpretation S T),
        HEq (F.theoryPullback B (Theory.ofInterpretation i)) (pullback i B.unop)) ∧
      (∀ {B B'} (f : B' ⟶ B) T, HEq (F.coefficientChange f.op T) (restrictCopyingCoefficients T f)) ∧
      (∀ B T, HEq (F.theoryUnit B T) (eqToIso (pullback_identity (S := T) B.unop).symm)) ∧
      (∀ B {S T W} (i : Interpretation S T) (j : Interpretation T W),
        HEq (F.theoryComposition B (Theory.ofInterpretation i) (Theory.ofInterpretation j))
          (eqToIso (pullback_composition (B := B.unop) i j))) ∧
      (∀ B T, HEq (F.coefficientUnit B T) (eqToIso (restrictCopyingCoefficients_id T B.unop))) ∧
      (∀ {B B' B''} (f : B' ⟶ B) (g : B'' ⟶ B') T,
        HEq (F.coefficientComposition f.op g.op T) (eqToIso (restrictCopyingCoefficients_comp T g f))) ∧
      (∀ {B B'} (f : B' ⟶ B) {S T} (i : Interpretation S T),
        HEq (F.interchange f.op (Theory.ofInterpretation i)) (interchange i f)) := by
  refine ⟨copyingRows.assemble copyingUnitNatural copyingCompNatural, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro R T
    exact heq_of_eq (copyingRows.readUnit copyingUnitNatural copyingCompNatural R T)
  · intro R X Y Z i j
    exact heq_of_eq (copyingRows.readComp copyingUnitNatural copyingCompNatural R
      (Theory.ofInterpretation i) (Theory.ofInterpretation j))
  · intro R T
    exact heq_of_eq ((copyingRows.readCoeffUnit copyingUnitNatural copyingCompNatural R T).trans
      (TheoryRows.natIso_transport ((copyingCoefficients T).map_id R)))
  · intro R S U f g T
    exact heq_of_eq ((copyingRows.readCoeffComp copyingUnitNatural copyingCompNatural f.op g.op T).trans
      (TheoryRows.natIso_transport_symm ((copyingCoefficients T).map_comp f.op g.op)))
  · intro R S f X Y i
    exact heq_of_eq (copyingRows.readInterchange copyingUnitNatural copyingCompNatural
      f.op (Theory.ofInterpretation i))

end CopyingTheory

end SHIGURE.SemanticChanges
