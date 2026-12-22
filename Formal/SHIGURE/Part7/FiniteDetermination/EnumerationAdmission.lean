import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationSteps
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationRestrictions
import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRules

/-! # The raw record groupoid of Definitions 8.1 and Theorem 23.2

## Implementation notes

A raw record retains both unrestricted worlds, the state function, the translation
label and the independent choices. Its comparisons use tagged bijections. On an
unlawful world different representatives of a theory interpretation can act
differently. We ask for primitive preservation along representatives of the given
interpretations. On lawful worlds the proof below recovers the specific words of
the catalogue. Requiring preservation along those particular words on every
unlawful world would constrain the input beyond the semantic comparison data.

The sole nullary rule writes a raw table with its choices. This presents the
output data of Definition 8.1 independently of any proposed generating syntax.
The subgroupoid is cut out by Laws, preservation and the primitive extra test.
Using the image of the rule as the criterion would include the failed tables.
-/

universe u v w r s b c

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation Labeling ConstrainedChanges

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {S : Steps L P}
variable {B : Type b} [Groupoid.{c} B]

namespace Labeling

/-- Definition 8.1 permits a structural comparison before either Law has
been checked. A primitive map over the indicated interpretation supplies it. -/
def transports (L : Labeling.{u,v,w} I) {i j : I} (g : i ⟶ j)
    (a : World (L.input i).frame) (d : World (L.input j).frame)
    (f : (L.input i).Tagged → (L.input j).Tagged) : Prop :=
  ∃ t : Interpretation (L.theory i) (L.theory j),
    Theory.ofInterpretation t = (L.theoryIso g).hom ∧
    ∃ p : (L.input i).Maps (L.input j) t a d, (L.input i).act (L.input j) t p.val = f

variable {a d : L.Node}

/-- For lawful tables, raw preservation produces a total arrow over the
specified theory morphism with precisely the prescribed state action. -/
theorem transports_hom {g : a.index ⟶ d.index} {f : a.States → d.States}
    (h : L.transports g a.value.val d.value.val f) :
    ∃ q : a.obj ⟶ d.obj, q.base = (L.theoryIso g).hom ∧ Total.action q = f := by
  obtain ⟨t,ht,p,hp⟩ := h
  let q := (L.input a.index).totalHomEquiv (L.input d.index) t a.value d.value p
  exact ⟨q.val,q.property.trans ht,hp⟩

/-- The two raw preservation hypotheses of Theorem 23.2 suffice to
recover the comparison using the catalogue's particular words. -/
theorem exists_arrow (g : a.index ⟶ d.index) (f : a.States ≃ d.States)
    (hf : L.transports g a.value.val d.value.val f)
    (hr : L.transports (Groupoid.inv g) d.value.val a.value.val f.symm) :
    ∃ p : Node.Arrow a d, p.1 = g ∧ Node.forward p = f := by
  obtain ⟨p,hp,ep⟩ := transports_hom (a := a) (d := d) hf
  obtain ⟨q,hq,eq⟩ := transports_hom (a := d) (d := a) hr
  let i := Total.ofInverse p q (L.theoryIso g) hp hq
    (by rw [eq,ep]; exact f.left_inv) (by rw [eq,ep]; exact f.right_inv)
  have ok : ∃ z : L.NativeIsos g a.value d.value,
      ⇑f = Total.action z.val.hom ∧ ⇑f.symm = Total.action z.val.inv :=
    ⟨⟨i,hp⟩,ep.symm,eq.symm⟩
  exact ⟨Node.pack g f f.symm ok,rfl,Node.forward_pack g f f.symm ok⟩

/-- Each checked node comparison gives an actual bijection of the finite
tagged carriers, with the recorded reverse table as its inverse. -/
def Node.bijection (p : Node.Arrow a d) : a.States ≃ d.States :=
  ⟨Node.forward p,Node.backward p,p.2.property.2.2.1,p.2.property.2.2.2⟩

/-- Both raw comparison tests hold for any of the computed node arrows. -/
theorem Node.bijection_transports (p : Node.Arrow a d) (g : a.index ⟶ d.index)
    (e : p.1 = g) :
    L.transports g a.value.val d.value.val (Node.bijection p) ∧
    L.transports (Groupoid.inv g) d.value.val a.value.val (Node.bijection p).symm := by
  subst g
  exact ⟨⟨L.word p.1,rfl,⟨p.2.val.1,p.2.property.1⟩,rfl⟩,
    ⟨L.word (Groupoid.inv p.1),rfl,⟨p.2.val.2,p.2.property.2.1⟩,rfl⟩⟩

end Labeling

namespace Steps

/-- All the comparison input data from Theorem 23.2 before testing preservation,
the state equation, admissibility or the specified correspondences. -/
@[ext]
structure Move (x y : S.Raw × B) where
  /-- The type comparison, retained even if the two projections coincide. -/
  label : x.1.tag ⟶ y.1.tag
  /-- The source states with their sorts. -/
  left : (S.left x.1.tag).Tagged ≃ (S.left y.1.tag).Tagged
  /-- The target states with their sorts. -/
  right : (S.right x.1.tag).Tagged ≃ (S.right y.1.tag).Tagged
  /-- The proposed correspondence of independent parameters and witnesses. -/
  aux : x.2 ⟶ y.2

namespace Move

variable {x y z : S.Raw × B}

/-- The componentwise identity before any comparison procedure is run. -/
def identity (x : S.Raw × B) : Move x x :=
  ⟨𝟙 _, Equiv.refl _, Equiv.refl _, 𝟙 _⟩

/-- The four input operations determine composition on primitive entries. -/
def comp (f : Move x y) (g : Move y z) : Move x z :=
  ⟨f.label ≫ g.label, f.left.trans g.left, f.right.trans g.right, f.aux ≫ g.aux⟩

/-- Reversal exchanges the forward and backward tables at both ends. -/
def reverse (f : Move x y) : Move y x :=
  ⟨Groupoid.inv f.label, f.left.symm, f.right.symm, Groupoid.inv f.aux⟩

/-- Raw version of the two structural comparisons and commuting square of
Definition 8.1. No Law or admissibility proof is needed for either record. -/
def structural (f : Move x y) : Prop :=
  (L.transports (S.src.map f.label) x.1.a y.1.a f.left ∧
    L.transports (Groupoid.inv (S.src.map f.label)) y.1.a x.1.a f.left.symm) ∧
  (L.transports (S.tgt.map f.label) x.1.b y.1.b f.right ∧
    L.transports (Groupoid.inv (S.tgt.map f.label)) y.1.b x.1.b f.right.symm) ∧
  (S.left y.1.tag).act (S.right y.1.tag) (S.word y.1.tag) y.1.state ∘ f.left =
    f.right ∘ (S.left x.1.tag).act (S.right x.1.tag) (S.word x.1.tag) x.1.state

variable {a d e : S.Solution} {p q t : B}

/-- Read all four primitive inputs of the comparison procedures from a
computed square and an independently chosen witness correspondence. -/
def read (f : a ⟶ d) (i : p ⟶ q) : Move (a.raw,p) (d.raw,q) :=
  ⟨f.val.1, Node.bijection f.val.2.1, Node.bijection f.val.2.2, i⟩

/-- The raw structural equations follow from both direction checks and the
state part of the semantic square. -/
theorem read_structural (f : a ⟶ d) (i : p ⟶ q) : (read f i).structural := by
  refine ⟨Node.bijection_transports _ _ f.property.1.1,
    Node.bijection_transports _ _ f.property.1.2, ?_⟩
  exact (Inventory.same_iff _ _ _ _).mp
    ((Solution.states_iff f.val f.property.1).mpr f.property.2)

/-- Conversely each raw structural comparison of two lawful records is
reconstructed by the commuting-square enumeration of Theorem 23.2. -/
theorem exists_read {m : Move (a.raw,p) (d.raw,q)} (h : m.structural) :
    ∃ f : a ⟶ d, read f m.aux = m := by
  obtain ⟨l,hl,el⟩ := Labeling.exists_arrow (a := a.source) (d := d.source)
    (S.src.map m.label) m.left h.1.1 h.1.2
  obtain ⟨r,hr,er⟩ := Labeling.exists_arrow (a := a.target) (d := d.target)
    (S.tgt.map m.label) m.right h.2.1.1 h.2.1.2
  let z : a.Pair d := (m.label,l,r)
  have ht : Solution.typed z := ⟨hl,hr⟩
  have hs : d.act ∘ Node.forward l = Node.forward r ∘ a.act := by
    rw [el,er]
    exact h.2.2
  have hc := (Solution.states_iff z ht).mp ((Inventory.same_iff _ _ _ _).mpr hs)
  exact ⟨⟨z,ht,hc⟩,Move.ext rfl (Equiv.ext (congrFun el)) (Equiv.ext (congrFun er)) rfl⟩

/-- The permitted type label and the two complete actions determine the
enumerated square. The witness correspondence remains a separate component. -/
theorem read_injective {f g : a ⟶ d} {i j : p ⟶ q} (h : read f i = read g j) :
    f = g ∧ i = j := by
  have hl := congrArg Move.label h
  refine ⟨Subtype.ext (Prod.ext hl (Prod.ext (Node.ext ?_ ?_) (Node.ext ?_ ?_))),
    congrArg Move.aux h⟩
  · exact f.property.1.1.trans ((congrArg S.src.map hl).trans g.property.1.1.symm)
  · exact congrArg Equiv.toFun (congrArg Move.left h)
  · exact f.property.1.2.trans ((congrArg S.tgt.map hl).trans g.property.1.2.symm)
  · exact congrArg Equiv.toFun (congrArg Move.right h)

/-- The computed identity reads as the raw identity. -/
theorem read_id (a : S.Solution) (p : B) :
    read (𝟙 a) (𝟙 p) = identity (a.raw,p) :=
  Move.ext rfl (Equiv.ext (congrFun (Node.forward_identity a.source)))
    (Equiv.ext (congrFun (Node.forward_identity a.target))) rfl

/-- Computed composites retain all the componentwise comparison operations. -/
theorem read_comp (f : a ⟶ d) (g : d ⟶ e) (i : p ⟶ q) (j : q ⟶ t) :
    read (f ≫ g) (i ≫ j) = (read f i).comp (read g j) :=
  Move.ext rfl (Equiv.ext (congrFun (Node.forward_compose f.val.2.1 g.val.2.1)))
    (Equiv.ext (congrFun (Node.forward_compose f.val.2.2 g.val.2.2))) rfl

/-- The computed inverse reads as the inverse of all four primitive entries. -/
theorem read_inv (f : a ⟶ d) (i : p ⟶ q) :
    read (Groupoid.inv f) (Groupoid.inv i) = (read f i).reverse :=
  Move.ext rfl (Equiv.ext (congrFun (Node.forward_reverse f.val.2.1)))
    (Equiv.ext (congrFun (Node.forward_reverse f.val.2.2))) rfl

end Move

/-- The supplementary terminating procedures of Theorem 23.2 operate on raw
records and raw comparisons. They have no list of lawful steps as input. -/
structure Admission (S : Steps L P) (B : Type b) [Groupoid.{c} B] where
  /-- Independent extra conditions on the table and its chosen data. -/
  extra : Procedure (S.Raw × B)
  /-- The specified comparison, parameter and witness tests. -/
  compare : ∀ x y : S.Raw × B, ComparisonTests (Move x y)

namespace Admission

variable (H : S.Admission B)

/-- Definition 8.1(3) tests both Laws, primitive preservation, and the
additional condition on the original assignment, including unlawful inputs. -/
def qualified (x : S.Raw × B) : Prop := S.valid x.1 ∧ H.extra.condition x

/-- The raw comparison relation intersects structural comparisons with all
three independent tests of Theorem 23.2. -/
def joins {x y : S.Raw × B} (f : Move x y) : Prop :=
  f.structural ∧ (H.compare x y).valid f

/-- The exact groupoid and invariance requirements of Definition 8.1(3),
before taking the full subgroupoid on the independent predicate. -/
structure Laws : Prop where
  /-- Every raw record has its identity comparison. -/
  refl : ∀ x, H.joins (Move.identity x)
  /-- Composition preserves the specified raw comparisons. -/
  trans : ∀ {x y z} (f : Move x y) (g : Move y z), H.joins f → H.joins g → H.joins (f.comp g)
  /-- Reversing an allowed comparison preserves the requirements. -/
  symm : ∀ {x y} (f : Move x y), H.joins f → H.joins f.reverse
  /-- Admissibility is invariant even for comparisons involving an unchecked table. -/
  invariant : ∀ {x y} (f : Move x y), H.joins f → (H.qualified x ↔ H.qualified y)

/-- One nullary declaration of a complete raw record. The type of its
parameter includes all theory labels and all possibly invalid tables. -/
def tableShape : RuleShape.{0} where
  TypeName := Unit
  outputType := ()
  Rule := Unit
  arity _ := 0
  inputType _ _ := ()
  resultType _ := ()

namespace Laws

variable {H} (h : H.Laws)

/-- Raw output of Definition 8.1 with its indicated comparison policy. -/
@[ext]
structure Record (h : H.Laws) where
  /-- Both unrestricted tables, their state map and all independent choices. -/
  data : S.Raw × B

/-- Componentwise operations give the groupoid on *all* raw records.
The structural and auxiliary conditions enter through the stated closure laws. -/
instance : Groupoid h.Record where
  Hom x y := {f : Move x.data y.data // H.joins f}
  id x := ⟨Move.identity _,h.refl x.data⟩
  comp f g := ⟨f.val.comp g.val,h.trans _ _ f.property g.property⟩
  inv f := ⟨f.val.reverse,h.symm _ f.property⟩
  id_comp f := Subtype.ext (Move.ext (Category.id_comp f.val.label)
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (Category.id_comp f.val.aux))
  comp_id f := Subtype.ext (Move.ext (Category.comp_id f.val.label)
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (Category.comp_id f.val.aux))
  assoc f g k := Subtype.ext (Move.ext (Category.assoc f.val.label g.val.label k.val.label)
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
    (Category.assoc f.val.aux g.val.aux k.val.aux))
  inv_comp f := Subtype.ext (Move.ext (Groupoid.inv_comp f.val.label)
    (Equiv.ext f.val.left.apply_symm_apply) (Equiv.ext f.val.right.apply_symm_apply)
    (Groupoid.inv_comp f.val.aux))
  comp_inv f := Subtype.ext (Move.ext (Groupoid.comp_inv f.val.label)
    (Equiv.ext f.val.left.symm_apply_apply) (Equiv.ext f.val.right.symm_apply_apply)
    (Groupoid.comp_inv f.val.aux))

/-- Raw table declaration for the semantic output type in Part III.
The parameter can have a failing Law or a nonpreserving state map. -/
abbrev tables : RuleData tableShape where
  Data _ := h.Record
  Parameter _ := S.Raw × B
  domain _ := Set.univ
  interpret _ v := ⟨v.val.1⟩

/-- Part III's independent predicate specializes to the four primitive tests. -/
def Q : AdmissibleData h.tables := fun _ x => H.qualified x.data

/-- Read the independent semantic condition without evaluating any rule syntax. -/
theorem mem_iff (x : h.Record) :
    x ∈ h.Q tableShape.outputType ↔ S.valid x.data.1 ∧ H.extra.condition x.data := Iff.rfl

/-- Definition 8.1(3) on the original output type, including the failed tables. -/
theorem comparison_invariant : ComparisonInvariant h.tables h.Q :=
  fun f => h.invariant f.val f.property

/-- The actual full groupoid of Definition 8.1 used for Construction 8.8. -/
abbrev Adm := AdmissibleGroupoid h.tables h.Q

/-- Comparison invariance recovers the target without a second admissibility
proof. This works for every target in the raw groupoid. -/
def along (x : h.Adm) {y : h.Record} (f : x.obj ⟶ y) : h.Adm :=
  ⟨y,(h.comparison_invariant f).mp x.property⟩

/-- The entire raw arrow survives passage to the full subgroupoid. -/
def lift (x : h.Adm) {y : h.Record} (f : x.obj ⟶ y) : x ⟶ h.along x f :=
  ObjectProperty.homMk f

/-- The primitive part of an independently qualified record. -/
def step (x : h.Adm) : S.Solution := ⟨x.obj.data.1,x.property.1⟩

/-- A generated lawful step and a passing extra test supply the corresponding
record, keeping the entire auxiliary choice. -/
def ofStep (x : S.Solution) (p : B) (hp : H.extra.condition (x.raw,p)) : h.Adm :=
  ⟨⟨x.raw,p⟩,x.valid,hp⟩

/-- No record data are lost by reading a step and retaining the chosen values. -/
theorem of_step_eq (x : h.Adm) : h.ofStep (h.step x) x.obj.data.2 x.property.2 = x := rfl

variable {x y : h.Adm}

/-- Each raw comparison between qualified records gives a commuting square
of the computed steps, by both raw structural preservation directions. -/
private noncomputable def square (f : x ⟶ y) : h.step x ⟶ h.step y :=
  Classical.choose (Move.exists_read (a := h.step x) (d := h.step y)
    (m := f.hom.val) f.hom.property.1)

/-- Reading this square with the original correspondence recovers the
complete raw comparison, including its permitted type name. -/
private theorem read_square (f : x ⟶ y) :
    Move.read (h.square f) f.hom.val.aux = f.hom.val :=
  Classical.choose_spec (Move.exists_read (a := h.step x) (d := h.step y)
    (m := f.hom.val) f.hom.property.1)

/-- Definition 8.1 recovers a functor to the unfiltered step groupoid.
The comparison procedures can impose independent restrictions on its maps. -/
noncomputable def steps : h.Adm ⥤ S.Solution where
  obj := h.step
  map := h.square
  map_id x := (Move.read_injective ((h.read_square (𝟙 x)).trans
    (Move.read_id (h.step x) x.obj.data.2).symm)).1
  map_comp {x y z} f g := by
    have e := Move.read_comp (h.square f) (h.square g) f.hom.val.aux g.hom.val.aux
    rw [h.read_square f,h.read_square g] at e
    exact (Move.read_injective ((h.read_square (f ≫ g)).trans e.symm)).1

/-- The step functor and the original correspondence recover the actual
type comparison and both tagged bijections on each Hom. -/
theorem read_map (f : x ⟶ y) :
    Move.read (h.steps.map f) f.hom.val.aux = f.hom.val := h.read_square f

/-- Build an original comparison from a computed square passing all three
additional tests, with no further existence assumption. -/
def comparison (f : h.step x ⟶ h.step y) (i : x.obj.data.2 ⟶ y.obj.data.2)
    (ok : (H.compare x.obj.data y.obj.data).valid (Move.read f i)) : x ⟶ y :=
  ObjectProperty.homMk ⟨Move.read f i,Move.read_structural f i,ok⟩

/-- Recovery of the computed square is exact on every such comparison. -/
theorem map_comparison (f : h.step x ⟶ h.step y) (i : x.obj.data.2 ⟶ y.obj.data.2)
    (ok : (H.compare x.obj.data y.obj.data).valid (Move.read f i)) :
    h.steps.map (h.comparison f i ok) = f :=
  (Move.read_injective (h.read_map (h.comparison f i ok))).1

/-- Construction 8.8 forgets the auxiliary choices only in the displayed
change in the Chapter 7 total category. -/
noncomputable def native : h.Adm ⥤ SemanticChanges.ChangeGroupoid TotalModel.{u} :=
  h.steps ⋙ S.native

end Laws
end Admission
end Steps

end SHIGURE.FiniteDetermination.Search
