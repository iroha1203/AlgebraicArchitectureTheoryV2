import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationGroupoid
import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory

/-! # Enumerating native changes and their commuting squares (Theorem 23.2)

A type of change specifies the translation and both endpoint types in
advance. The algorithm enumerates both model tables and the whole state
map, then checks the two theories and primitive preservation. A second
algorithm enumerates all permitted comparisons, including their inverse
state functions, before checking the type components and the square.
The type and its projections remain visible under composition.

## Implementation notes

Definition 8.1 places the primitive state functions over a prescribed interpretation,
which fixes their target sorts. Restricting the candidates to carrier permutations
would discard noninvertible changes. Only the later comparison test enumerates inverse
functions.
-/

universe u v w r s

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation Labeling

variable {I : Type w} [Groupoid.{v} I] (L : Labeling.{u,v,w} I)
variable (P : Type r) [Groupoid.{s} P]

/-- Theory-level data of a native change. Neither endpoint is a model.
The equality of interpretations in each prescribed square is part of
the input groupoid of allowed type comparisons in Theorem 23.2. -/
structure Steps where
  /-- Endpoint type and its induced allowed comparison at the source. -/
  src : P ⥤ I
  /-- Endpoint type and its induced allowed comparison at the target. -/
  tgt : P ⥤ I
  /-- Keep the representative operation words of the change itself. -/
  word : ∀ p, Interpretation (L.theory (src.obj p)) (L.theory (tgt.obj p))
  /-- The Chapter 7 equation on theory components. -/
  square : ∀ {p q : P} (f : p ⟶ q),
    (L.theoryIso (src.map f)).hom ≫ Theory.ofInterpretation (word q) =
      Theory.ofInterpretation (word p) ≫ (L.theoryIso (tgt.map f)).hom

namespace Steps

variable {L P} (S : Steps L P)

/-- Source inventory for this change type. -/
abbrev left (p : P) := L.input (S.src.obj p)

/-- Target inventory for this change type. -/
abbrev right (p : P) := L.input (S.tgt.obj p)

/-- A type code, two unrestricted endpoint tables and an unrestricted state function. -/
structure Raw where
  /-- The original type label includes its translation. -/
  tag : P
  /-- All operation, relation, domain and named data at the source. -/
  a : World (S.left tag).frame
  /-- All such data at the target. -/
  b : World (S.right tag).frame
  /-- Exactly the allowed sort map, before any preservation tests. -/
  state : (S.left tag).State (S.right tag) (S.word tag)

/-- The ambient search has no semantic arrows as input. -/
def candidates (K : Catalogue P) : Enumeration S.Raw :=
  recode (sigma K.types fun p => product (S.left p).candidates
    (product (S.right p).candidates ((S.left p).states (S.right p) (S.word p))))
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
      invFun := fun x => ⟨x.tag,x.a,x.b,x.state⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The three clauses for actual changes from the two theories and the primitive record. -/
def valid (x : S.Raw) : Prop :=
  (L.theory (S.src.obj x.tag)).Holds x.a.model ∧
  (L.theory (S.tgt.obj x.tag)).Holds x.b.model ∧
  ((S.left x.tag).record (S.right x.tag) (S.word x.tag) x.a x.b x.state).rawPrimitivePreserves

/-- Execute every clause at every raw state assignment, retaining separate failure tags. -/
def scan : Scan S.valid where
  failures x :=
    ((S.left x.tag).lawScan .sourceLaw).failures x.a ++
    (((S.right x.tag).lawScan .targetLaw).failures x.b ++
      ((S.left x.tag).preservation (S.right x.tag) (S.word x.tag) x.a x.b).failures x.state)
  correct x := by simp only [List.append_eq_nil_iff, Scan.correct, valid]

/-- The finite output before additional candidate and witness filters. -/
structure Solution where
  /-- All the actual tables, with the type label. -/
  raw : S.Raw
  /-- The checked conditions of Definition 8.1. -/
  valid : S.valid raw

/-- Traverse all and only the survivors of the raw computation. -/
def enumerate (K : Catalogue P) : Enumeration S.Solution :=
  recode (S.scan.solutions (S.candidates K))
    { toFun := fun x => ⟨x.val,x.property⟩
      invFun := fun x => ⟨x.raw,x.valid⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- An empty search supplies a complete, replayable exclusion certificate. -/
theorem missing_iff (K : Catalogue P) :
    S.scan.replay (S.candidates K) (S.scan.log (S.candidates K)) = true ↔ IsEmpty S.Solution := by
  rw [Scan.replay_log]
  exact ⟨fun h => ⟨fun x => h ⟨x.raw,x.valid⟩⟩,
    fun h ⟨x,hx⟩ => h.false ⟨x,hx⟩⟩

namespace Solution

variable {S} (x : S.Solution)

/-- Recover the exact left endpoint, including its name. -/
def source : L.Node := ⟨S.src.obj x.raw.tag, x.raw.a, x.valid.1⟩

/-- Recover the exact right endpoint, including its name. -/
def target : L.Node := ⟨S.tgt.obj x.raw.tag, x.raw.b, x.valid.2.1⟩

/-- Evaluate the state part of a single step on a tagged value. -/
def act : x.source.States → x.target.States :=
  (S.left x.raw.tag).act (S.right x.raw.tag) (S.word x.raw.tag) x.raw.state

/-- Semantic change in the actual total category. -/
noncomputable def hom : x.source.obj ⟶ x.target.obj :=
  ((S.left x.raw.tag).totalHomEquiv (S.right x.raw.tag) (S.word x.raw.tag)
    x.source.value x.target.value ⟨x.raw.state,x.valid.2.2⟩).val

/-- Both operation words and state maps agree with the retained data. -/
theorem hom_base : x.hom.base = Theory.ofInterpretation (S.word x.raw.tag) := rfl

/-- The complete semantic action is precisely the computed one. -/
theorem hom_act : Total.action x.hom = x.act := rfl

end Solution

/-- Semantic specification, ranging over all original arrows on the listed carriers. -/
noncomputable abbrev Native := Σ p : P, Σ a : (S.left p).Lawful, Σ b : (S.right p).Lawful,
  (S.left p).Over (S.right p) (S.word p) a b

/-- The search retains every genuine change with its full type and endpoint data. -/
noncomputable def nativeEquiv : S.Solution ≃ S.Native where
  toFun x := ⟨x.raw.tag, x.source.value, x.target.value, x.hom, x.hom_base⟩
  invFun x :=
    let f := ((S.left x.1).totalHomEquiv (S.right x.1) (S.word x.1)
      x.2.1 x.2.2.1).symm x.2.2.2
    ⟨⟨x.1, x.2.1.val, x.2.2.1.val, f.val⟩, x.2.1.property, x.2.2.1.property, f.property⟩
  left_inv x := by
    rcases x with ⟨⟨p,a,b,f⟩, ha,hb,hf⟩
    let e := (S.left p).totalHomEquiv (S.right p) (S.word p) ⟨a,ha⟩ ⟨b,hb⟩
    exact congrArg (fun t => (⟨⟨p,a,b,t.val⟩,ha,hb,t.property⟩ : S.Solution))
      (e.symm_apply_apply ⟨f,hf⟩)
  right_inv x := by
    rcases x with ⟨p,a,b,f⟩
    exact congrArg (fun t => (⟨p,a,b,t⟩ : S.Native))
      (((S.left p).totalHomEquiv (S.right p) (S.word p) a b).apply_symm_apply f)

namespace Solution

variable {S} (x y z : S.Solution)

/-- The three independent finite choices for a candidate comparison. -/
abbrev Pair :=
  (x.raw.tag ⟶ y.raw.tag) × (x.source ⟶ y.source) × (x.target ⟶ y.target)

/-- Exhaust every type comparison and both endpoint isomorphism tables. -/
def pairs (J : Catalogue I) (K : Catalogue P) : Enumeration (Pair x y) :=
  product (K.comparisons x.raw.tag y.raw.tag)
    (product (Node.arrows J x.source y.source) (Node.arrows J x.target y.target))

variable {x y z}

/-- Both type projections must be exactly the prescribed ones. -/
def typed (f : x.Pair y) : Prop :=
  f.2.1.1 = S.src.map f.1 ∧ f.2.2.1 = S.tgt.map f.1

/-- The comparison is an actual square of semantic changes. -/
def commutes (f : x.Pair y) : Prop :=
  (Node.realize f.2.1).hom ≫ y.hom = x.hom ≫ (Node.realize f.2.2).hom

/-- State comparison is checked for every input, including its target-sort tag. -/
def states (f : x.Pair y) : Bool :=
  (S.left x.raw.tag).same (S.right y.raw.tag)
    (y.act ∘ Node.forward f.2.1) (Node.forward f.2.2 ∘ x.act)

/-- The type restriction and the computed square test together recover the
full dependent semantic equation. The square of type maps alone would not suffice. -/
theorem states_iff (f : x.Pair y) (h : typed f) : states f = true ↔ commutes f := by
  rw [states, Inventory.same_iff, commutes, Total.eq_iff, Total.action_comp, Total.action_comp]
  have th : ((Node.realize f.2.1).hom ≫ y.hom).base =
      (x.hom ≫ (Node.realize f.2.2).hom).base := by
    change (Node.realize f.2.1).hom.base ≫ y.hom.base =
      x.hom.base ≫ (Node.realize f.2.2).hom.base
    rw [Node.realize_base, Node.realize_base, x.hom_base, y.hom_base, h.1, h.2]
    exact S.square f.1
  exact (and_iff_right th).symm

/-- Check a square without constructing a semantic arrow during search. -/
def inspect (J : Catalogue I) (x y : S.Solution) :
    Scan (fun f : x.Pair y => typed f ∧ commutes f) :=
  letI := J.equal
  let a : Scan (fun f : x.Pair y => typed f) := Scan.test .theory
    (fun f => @decide _ (J.equal _ _ f.2.1.1 (S.src.map f.1)) &&
      @decide _ (J.equal _ _ f.2.2.1 (S.tgt.map f.1)))
    (fun _ => by
      rw [Bool.and_eq_true]
      exact and_congr decide_eq_true_iff decide_eq_true_iff)
  let b : Scan (fun f : x.Pair y => states f = true) := Scan.test .state states (fun _ => Iff.rfl)
  (a.both b).iff fun f => and_congr_right (states_iff f)

/-- Exact output of the commuting-square search at two specified changes. -/
abbrev Comparison (x y : S.Solution) := {f : x.Pair y // typed f ∧ commutes f}

/-- The executable identity is componentwise. -/
def identity (x : S.Solution) : Comparison x x := by
  refine ⟨⟨𝟙 _, Node.identity _, Node.identity _⟩,
    ⟨(S.src.map_id _).symm, (S.tgt.map_id _).symm⟩, ?_⟩
  change (Node.realize (Node.identity x.source)).hom ≫ x.hom =
    x.hom ≫ (Node.realize (Node.identity x.target)).hom
  rw [Node.realize_identity, Node.realize_identity, Iso.refl_hom, Iso.refl_hom,
    Category.id_comp, Category.comp_id]

/-- Change-type composition and the two component compositions determine the full square. -/
def compose (f : Comparison x y) (g : Comparison y z) : Comparison x z := by
  refine ⟨⟨f.val.1 ≫ g.val.1, Node.compose f.val.2.1 g.val.2.1,
    Node.compose f.val.2.2 g.val.2.2⟩, ⟨?_,?_⟩, ?_⟩
  · exact (congrArg₂ (fun a b => a ≫ b) f.property.1.1 g.property.1.1).trans
      (S.src.map_comp _ _).symm
  · exact (congrArg₂ (fun a b => a ≫ b) f.property.1.2 g.property.1.2).trans
      (S.tgt.map_comp _ _).symm
  · change (Node.realize (Node.compose f.val.2.1 g.val.2.1)).hom ≫ z.hom =
      x.hom ≫ (Node.realize (Node.compose f.val.2.2 g.val.2.2)).hom
    have hf := f.property.2
    have hg := g.property.2
    unfold commutes at hf hg
    rw [Node.realize_compose, Node.realize_compose, Iso.trans_hom, Iso.trans_hom,
      Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

/-- The inverse square uses inverse type and state components. -/
def reverse (f : Comparison x y) : Comparison y x := by
  refine ⟨⟨Groupoid.inv f.val.1, Node.reverse f.val.2.1, Node.reverse f.val.2.2⟩,
    ⟨?_,?_⟩, ?_⟩
  · change Groupoid.inv f.val.2.1.1 = S.src.map (Groupoid.inv f.val.1)
    rw [f.property.1.1, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, S.src.map_inv]
  · change Groupoid.inv f.val.2.2.1 = S.tgt.map (Groupoid.inv f.val.1)
    rw [f.property.1.2, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, S.tgt.map_inv]
  · change (Node.realize (Node.reverse f.val.2.1)).hom ≫ x.hom =
      y.hom ≫ (Node.realize (Node.reverse f.val.2.2)).hom
    rw [Node.realize_reverse, Node.realize_reverse, Iso.symm_hom, Iso.symm_hom]
    have hf := f.property.2
    unfold commutes at hf
    apply (cancel_epi (Node.realize f.val.2.1).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, hf, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

/-- Every operation on the surviving table groupoid is computed from the original names. -/
instance : Groupoid S.Solution where
  Hom := Comparison
  id := identity
  comp := compose
  inv := reverse
  id_comp f := Subtype.ext (Prod.ext (Category.id_comp f.val.1)
    (Prod.ext (Category.id_comp f.val.2.1) (Category.id_comp f.val.2.2)))
  comp_id f := Subtype.ext (Prod.ext (Category.comp_id f.val.1)
    (Prod.ext (Category.comp_id f.val.2.1) (Category.comp_id f.val.2.2)))
  assoc f g h := Subtype.ext (Prod.ext (Category.assoc f.val.1 g.val.1 h.val.1)
    (Prod.ext (Category.assoc f.val.2.1 g.val.2.1 h.val.2.1)
      (Category.assoc f.val.2.2 g.val.2.2 h.val.2.2)))
  inv_comp f := Subtype.ext (Prod.ext (Groupoid.inv_comp f.val.1)
    (Prod.ext (Groupoid.inv_comp f.val.2.1) (Groupoid.inv_comp f.val.2.2)))
  comp_inv f := Subtype.ext (Prod.ext (Groupoid.comp_inv f.val.1)
    (Prod.ext (Groupoid.comp_inv f.val.2.1) (Groupoid.comp_inv f.val.2.2)))

/-- All comparison arrows, with the fixed endpoints and the original type labels. -/
def arrows (J : Catalogue I) (K : Catalogue P) (x y : S.Solution) : Enumeration (x ⟶ y) :=
  (inspect J x y).solutions (x.pairs y J K)

/-- Native endpoint components, retaining the permitted comparison names. -/
noncomputable abbrev Components (a b : L.Node) :=
  Σ g : a.index ⟶ b.index, L.NativeIsos g a.value b.value

/-- A type comparison and two actual endpoint isomorphisms satisfying the original square. -/
noncomputable abbrev NativeSquare (x y : S.Solution) :=
  {f : (x.raw.tag ⟶ y.raw.tag) × Components x.source y.source × Components x.target y.target //
    (f.2.1.1 = S.src.map f.1 ∧ f.2.2.1 = S.tgt.map f.1) ∧
    f.2.1.2.val.hom ≫ y.hom = x.hom ≫ f.2.2.2.val.hom}

/-- Every actual comparison of the prescribed types occurs, with both components. -/
noncomputable def squareEquiv (x y : S.Solution) : (x ⟶ y) ≃ NativeSquare x y :=
  Equiv.subtypeEquiv
    (Equiv.prodCongr (Equiv.refl (x.raw.tag ⟶ y.raw.tag)) (Equiv.prodCongr (Node.allEquiv x.source y.source)
      (Node.allEquiv x.target y.target))) (fun _ => Iff.rfl)

end Solution

/-- Computable left endpoint and left comparison. -/
def sourceFunctor : S.Solution ⥤ L.Node where
  obj x := x.source
  map f := f.val.2.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Computable right endpoint and right comparison. -/
def targetFunctor : S.Solution ⥤ L.Node where
  obj x := x.target
  map f := f.val.2.2
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forget the presentation but keep both actual endpoint isomorphisms of Chapter 7. -/
noncomputable def native : S.Solution ⥤ SemanticChanges.ChangeGroupoid TotalModel.{u} where
  obj x := SemanticChanges.change _ x.hom
  map {x y} f := ⟨Arrow.isoMk' x.hom y.hom (Node.realize f.val.2.1)
    (Node.realize f.val.2.2) f.property.2⟩
  map_id x := by
    apply Core.hom_ext
    apply Arrow.hom_ext
    · exact congrArg Iso.hom (Node.realize_identity x.source)
    · exact congrArg Iso.hom (Node.realize_identity x.target)
  map_comp f g := by
    apply Core.hom_ext
    apply Arrow.hom_ext
    · exact congrArg Iso.hom (Node.realize_compose f.val.2.1 g.val.2.1)
    · exact congrArg Iso.hom (Node.realize_compose f.val.2.2 g.val.2.2)

/-- Left endpoint evaluation agrees on both objects and arrows. -/
theorem source_eq :
    S.sourceFunctor ⋙ Node.native L = S.native ⋙ SemanticChanges.source TotalModel := rfl

/-- Right endpoint evaluation agrees on both objects and arrows. -/
theorem target_eq :
    S.targetFunctor ⋙ Node.native L = S.native ⋙ SemanticChanges.target TotalModel := rfl


end Steps

end SHIGURE.FiniteDetermination.Search
