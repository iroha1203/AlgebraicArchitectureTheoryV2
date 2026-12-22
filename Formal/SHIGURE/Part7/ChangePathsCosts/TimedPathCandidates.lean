import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathOperations
import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathSearch
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationConditional
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationRestrictions
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationSteps

/-! # From the primitive inputs of Theorem 23.2 to timed paths (Theorem E.6)

## Implementation notes

The computation takes inventories, finite type catalogues, admissibility procedures
and witness comparisons. It constructs the actual traversals of states, changes
and squares. It never assumes a finite list of solved paths or of their morphisms.
The fixed family uses the original total category and restricts identifications
by the allowed theory interpretations in that category.

The comparison of two endpoint actions may have several type names. Its test
compares their actual interpretations and state functions. Within an entire rule
comparison the original change type comparison and the witness correspondence
are data, retained in addition to both endpoint maps. The endpoint type names
are forced by the two projections of the change type comparison.
-/

namespace SHIGURE.TimedPaths.Native

open CategoryTheory SHIGURE.Observation SHIGURE.TreeOptimization
  SHIGURE.FiniteDetermination.Search SHIGURE.FiniteDetermination.Search.Labeling

universe u v w p ph b bh j q

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
    {P : Type p} [Groupoid.{ph} P] {B : Type b} [Groupoid.{bh} B]
    (S : Steps L P) (D : Restrictions S.Solution B)

/-- Source of the actual rule table with parameters, witnesses and admissibility. -/
abbrev src := D.underlying ⋙ S.sourceFunctor

/-- Target of the witnessed rule table. -/
abbrev tgt := D.underlying ⋙ S.targetFunctor

/-- Read the models, arrows and squares of Theorems 22.2 and 23.2 in the original
semantic category. Both endpoint functors agree definitionally. -/
noncomputable def reading : Reading (src S D) (tgt S D) TotalModel.{u} where
  states := Node.native L
  steps := D.underlying ⋙ S.native
  src := Iso.refl _
  tgt := Iso.refl _

/-- Every allowed theory component and actual total isomorphism has a table entry.
The converse recovers the original allowed component from any table entry. -/
theorem allowed_iff (x y : L.Node)
    (f : (Node.native L).obj x ⟶ (Node.native L).obj y) :
    (∃ g : x.index ⟶ y.index, f.iso.hom.base = (L.theoryIso g).hom) ↔
      ∃ h : x ⟶ y, (Node.native L).map h = f := by
  constructor
  · rintro ⟨g, hg⟩
    let z : L.NativeIsos g x.value y.value := ⟨f.iso, hg⟩
    refine ⟨⟨g, (L.isoEquiv g _ _).symm z⟩, Core.hom_ext ?_⟩
    exact congrArg (fun h => h.val.hom) ((L.isoEquiv g _ _).apply_symm_apply z)
  · rintro ⟨h, rfl⟩
    exact ⟨h.1, Node.realize_base h⟩

variable (K : Catalogue I) (M : Catalogue P) (N : Catalogue B) (t : TheoryEquality L)

/-- Generate the legal one-step records and their full witness data from scratch. -/
def rules : Enumeration D.Record :=
  D.enumerate (S.enumerate M) N.types

/-- Generate every permitted square together with its witness correspondence. -/
def ruleArrows (x y : D.Record) : Enumeration (x ⟶ y) :=
  D.arrows (Steps.Solution.arrows K M) N.comparisons x y

/-- Each native total arrow with accepted witness data has an enumerated rule,
including its particular type and endpoint models. -/
theorem rules_cover (z : S.Native) (w : B)
    (h : D.objects.valid (S.nativeEquiv.symm z, w)) :
    ∃ e ∈ (rules S D M N).values, S.nativeEquiv e.data.1 = z ∧ e.data.2 = w :=
  ⟨⟨_, h⟩, (rules S D M N).complete _, S.nativeEquiv.apply_symm_apply z, rfl⟩

/-- Every genuine commuting square with an allowed witness action has an entry. -/
theorem ruleArrows_cover (x y : D.Record)
    (z : Steps.Solution.NativeSquare x.data.1 y.data.1) (w : x.data.2 ⟶ y.data.2)
    (h : (D.compare x.data y.data).valid
      ((Steps.Solution.squareEquiv x.data.1 y.data.1).symm z, w)) :
    ∃ f ∈ (ruleArrows S D K M N x y).values,
      Steps.Solution.squareEquiv x.data.1 y.data.1 f.val.1 = z ∧ f.val.2 = w :=
  ⟨⟨_, h⟩, (ruleArrows S D K M N x y).complete _,
    (Steps.Solution.squareEquiv x.data.1 y.data.1).apply_symm_apply z, rfl⟩

/-- Check the actual interpreted endpoint isomorphisms, allowing repeated type names. -/
def same {x y : L.Node} (f g : x ⟶ y) : Bool :=
  Node.sameRealization t.test f g

/-- The executable endpoint test has exactly the semantics used in the pullback. -/
theorem same_iff {x y : L.Node} (f g : x ⟶ y) :
    same t f g = true ↔ (Node.native L).map f = (Node.native L).map g := by
  rw [same, Node.sameRealization_iff t.test t.correct]
  exact ⟨fun h => Core.hom_ext (congrArg Iso.hom h), fun h => congrArg CoreHom.iso h⟩

/-- Test change-type, source, target and witness actions before comparing paths. -/
def equalRules {x y : D.Record} (f g : x ⟶ y) : Bool :=
  @decide _ (M.equal _ _ f.val.1.val.1 g.val.1.val.1) &&
    (Node.equal K f.val.1.val.2.1 g.val.1.val.2.1 &&
      (Node.equal K f.val.1.val.2.2 g.val.1.val.2.2 &&
        @decide _ (N.equal _ _ f.val.2 g.val.2)))

/-- All four tests together separate the genuine rule comparisons. -/
theorem equalRules_iff {x y : D.Record} (f g : x ⟶ y) :
    equalRules S D K M N f g = true ↔ f = g := by
  letI := M.equal x.data.1.raw.tag y.data.1.raw.tag
  letI := N.equal x.data.2 y.data.2
  simp only [equalRules, Bool.and_eq_true, decide_eq_true_iff, Node.equal_iff]
  constructor
  · rintro ⟨ht, hs, hd, hw⟩
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ht (Prod.ext hs hd))) hw)
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩

section TheoryPairs

variable (typed : ∀ p q, Function.Injective (fun f : p ⟶ q =>
  ((L.theoryIso (S.src.map f)).hom, (L.theoryIso (S.tgt.map f)).hom)))

include typed

/-- In the catalogue of Theorem 23.2 a type comparison is the actual pair of
theory isomorphisms. This separates squares even if neither projection alone
is faithful. -/
theorem native_injective {x y : S.Solution} :
    Function.Injective (S.native.map : (x ⟶ y) → _) := by
  intro f g h
  have hs : (Node.realize f.val.2.1).hom = (Node.realize g.val.2.1).hom :=
    congrArg (fun a => a.iso.hom.left) h
  have ht : (Node.realize f.val.2.2).hom = (Node.realize g.val.2.2).hom :=
    congrArg (fun a => a.iso.hom.right) h
  have es := (Total.eq_iff _ _).mp hs
  have et := (Total.eq_iff _ _).mp ht
  have hp : f.val.1 = g.val.1 := by
    apply typed
    apply Prod.ext
    · change (L.theoryIso (S.src.map f.val.1)).hom = (L.theoryIso (S.src.map g.val.1)).hom
      rw [← f.property.1.1, ← g.property.1.1, ← Node.realize_base, ← Node.realize_base]
      exact es.1
    · change (L.theoryIso (S.tgt.map f.val.1)).hom = (L.theoryIso (S.tgt.map g.val.1)).hom
      rw [← f.property.1.2, ← g.property.1.2, ← Node.realize_base, ← Node.realize_base]
      exact et.1
  refine Subtype.ext (Prod.ext hp (Prod.ext (Node.ext ?_ es.2) (Node.ext ?_ et.2)))
  · rw [f.property.1.1, g.property.1.1, hp]
  · rw [f.property.1.2, g.property.1.2, hp]

/-- Executable equality checks exactly the original change square and witness
correspondence. A second name alone can never produce another arrow. -/
theorem equalRules_iff_native {x y : D.Record} (f g : x ⟶ y) :
    equalRules S D K M N f g = true ↔
      (reading S D).steps.map f = (reading S D).steps.map g ∧
      D.witnesses.map f = D.witnesses.map g := by
  rw [equalRules_iff]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hs, hw⟩
    exact Subtype.ext (Prod.ext (native_injective S typed (x := x.data.1) (y := y.data.1) hs) hw)

end TheoryPairs

variable {J : Type j} [DecidableEq J] {n : ℕ} (pos : J → Fin (n + 1)) (fixed : J → L.Node)

/-- The raw timed candidates include all the externally fixed identifications. -/
abbrev Tables := PathTable (src S D) (tgt S D) n pos fixed

variable (pins : Enumeration J) {Q : Type q} [Fintype Q] (c : Q → D.Record → ℚ≥0)

/-- Compute all minimizers directly from the given inventories and stopping tests. -/
def optimize {H : Tables S D pos fixed → Prop} (s : Scan H) :
    Value × List (Tables S D pos fixed) :=
  PathTable.search pins (Node.enumerate L K) (rules S D M N) (Node.arrows K) s c

/-- Read every allowed comparison of two path tables from the primitive searches. -/
def arrows (x y : Tables S D pos fixed) : List (Parts x y) :=
  comparisons x y pins (same t) (Node.arrows K) (ruleArrows S D K M N)

/-- A retained primitive row gives an actual morphism in the fixed path groupoid. -/
noncomputable def realize (x y : Tables S D pos fixed)
    (a : Parts x y) (h : a ∈ arrows S D K M N t pos fixed pins x y) :
    (reading S D).path x ⟶ (reading S D).path y :=
  (reading S D).comparison x y pins (same t) (same_iff t) (Node.arrows K)
    (ruleArrows S D K M N) a h

omit [DecidableEq J] in
/-- No extra comparisons arise from the use of indexed lists in the traversal. -/
theorem separation (x y : Tables S D pos fixed) (a b : Parts x y)
    (ha : a ∈ arrows S D K M N t pos fixed pins x y)
    (hb : b ∈ arrows S D K M N t pos fixed pins x y) :
    sameParts x y (same t) (equalRules S D K M N) a b = true ↔
      realize S D K M N t pos fixed pins x y a ha =
        realize S D K M N t pos fixed pins x y b hb :=
  (reading S D).sameParts_iff x y pins (same t) (same_iff t)
    (Node.arrows K) (ruleArrows S D K M N)
    (equalRules S D K M N) (equalRules_iff S D K M N) a b ha hb

variable (legal : (reading S D).Paths pos fixed → Prop)
    (s : Scan (fun x : Tables S D pos fixed => legal ((reading S D).path x)))

/-- The computed value is infinite precisely when no actual named path satisfies
the prescribed fixed identifications, theory restrictions and evaluation conditions. -/
theorem empty_iff :
    (optimize S D K M N pos fixed pins c s).1 = ⊤ ↔
      ¬ ∃ z, (reading S D).family pos fixed
        (fun x y f => ∃ g : x.index ⟶ y.index, f.iso.hom.base = (L.theoryIso g).hom)
        legal z :=
  (reading S D).search_eq_top_iff pos fixed _ legal allowed_iff c pins
    (Node.enumerate L K) (rules S D M N) (Node.arrows K) s

/-- Theorem E.6 with the actual finite-carrier input of Theorem 23.2.
Every returned path has the computed value and every legal path of that value occurs. -/
theorem objects_iff (z : (reading S D).Paths pos fixed) :
    z ∈ (optimize S D K M N pos fixed pins c s).2.map (reading S D).path ↔
      (reading S D).family pos fixed
        (fun x y f => ∃ g : x.index ⟶ y.index, f.iso.hom.base = (L.theoryIso g).hom)
        legal z ∧
      ((reading S D).cost pos fixed c z : Value) =
        (optimize S D K M N pos fixed pins c s).1 :=
  (reading S D).mem_search_iff_value pos fixed _ legal allowed_iff c pins
    (Node.enumerate L K) (rules S D M N) (Node.arrows K) s z

/-- Theorem E.6, the actual full optimal groupoid over the finite-carrier input.
Only a pin at the initial time is needed for fullness. The other pins include the
terminal one and any fixed intermediate observations, even at coincident times. -/
theorem recover_full (h₀ : ∃ k, pos k = 0)
    (x y : (reading S D).Optimal pos fixed
      (fun u v f => ∃ g : u.index ⟶ v.index, f.iso.hom.base = (L.theoryIso g).hom) legal c) :
    let out := (optimize S D K M N pos fixed pins c s).2
    ∃ u ∈ out, ∃ v ∈ out,
      ∃ hu : (reading S D).path u = x.obj, ∃ hv : (reading S D).path v = y.obj,
      ∀ f : x ⟶ y, ∃ a, ∃ ha : a ∈ arrows S D K M N t pos fixed pins u v,
        realize S D K M N t pos fixed pins u v a ha =
          eqToHom hu ≫ f.hom ≫ eqToHom hv.symm :=
  (reading S D).recover_full pos fixed _ legal allowed_iff c pins
    (Node.enumerate L K) (rules S D M N) (Node.arrows K) s h₀
    (same t) (same_iff t) (ruleArrows S D K M N) x y

end SHIGURE.TimedPaths.Native
