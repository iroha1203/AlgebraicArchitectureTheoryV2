import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationCompletion
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationRestrictions
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationSteps

/-! # The finite-carrier algorithm of Theorem 23.2

## Implementation notes

The two entry points start from inventories, translations, type catalogues
and fixed data. The independent parameters and witnesses form a finite
groupoid of raw choices. Conditions on records and comparisons are supplied
as total procedures. All semantic arrows in the output are recovered from
the tables. A negative certificate includes the earlier rejection blocks,
so that an empty intermediate list does not discard its explanation.
-/

universe u v w r s t z k l b c

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation Labeling Presentation

/-- A finite groupoid presentation that actually enumerates every Hom of
the given groupoid. Its identities, composites and inverses use that groupoid. -/
structure Batch (A : Type u) [Groupoid.{v} A] where
  /-- A finite traversal of all the objects. -/
  objects : Enumeration A
  /-- A finite traversal at each ordered pair of objects. -/
  arrows : ∀ x y : A, Enumeration (x ⟶ y)

namespace Batch

variable {A : Type u} [Groupoid.{v} A] (d : Batch A)

/-- All comparison records, including their endpoints. -/
def all : Enumeration (Σ x y : A, (x ⟶ y)) :=
  sigma d.objects fun x => sigma d.objects fun y => d.arrows x y

/-- All composable pairs, with all three of their endpoints. -/
def pairs : Enumeration (Σ x y z : A, (x ⟶ y) × (y ⟶ z)) :=
  sigma d.objects fun x => sigma d.objects fun y => sigma d.objects fun z =>
    product (d.arrows x y) (d.arrows y z)

/-- Compute the composition table from the actual componentwise operations. -/
def compositions : List (Σ x y z : A, (x ⟶ y) × (y ⟶ z) × (x ⟶ z)) :=
  d.pairs.values.map fun p =>
    ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2,p.2.2.2.1 ≫ p.2.2.2.2⟩

/-- The printed table contains every composition of the underlying groupoid. -/
theorem complete {x y z : A} (f : x ⟶ y) (g : y ⟶ z) :
    ⟨x,y,z,f,g,f ≫ g⟩ ∈ d.compositions :=
  List.mem_map.mpr ⟨⟨x,y,z,f,g⟩, d.pairs.complete _, rfl⟩

/-- Conversely every row of the composition table is correct. -/
theorem sound (p : Σ x y z : A, (x ⟶ y) × (y ⟶ z) × (x ⟶ z))
    (h : p ∈ d.compositions) : p.2.2.2.2.2 = p.2.2.2.1 ≫ p.2.2.2.2.1 := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
  rfl

/-- The identities and inverses are present in this very same enumeration. -/
theorem units {x y : A} (f : x ⟶ y) :
    ⟨x,x,𝟙 x⟩ ∈ d.all.values ∧ ⟨y,y,𝟙 y⟩ ∈ d.all.values ∧
      ⟨y,x,Groupoid.inv f⟩ ∈ d.all.values :=
  ⟨d.all.complete _,d.all.complete _,d.all.complete _⟩

end Batch

/-- A raw value of the parameters and witnesses. `W q` lists the actual names
carried by a record with value `q`, before comparison tests are imposed. -/
structure Choice {Q : Type u} (W : Q → Type v) where
  /-- The chosen value, including any parameter and selected witness. -/
  value : Q

namespace Choice

variable {Q : Type u} {W : Q → Type v}

/-- At the raw stage all bijections of named witnesses are possible. -/
instance : Groupoid (Choice W) where
  Hom x y := W x.value ≃ W y.value
  id x := Equiv.refl (W x.value)
  comp f g := f.trans g
  inv f := f.symm
  id_comp _ := Equiv.ext fun _ => rfl
  comp_id _ := Equiv.ext fun _ => rfl
  assoc _ _ _ := Equiv.ext fun _ => rfl
  inv_comp f := Equiv.ext f.apply_symm_apply
  comp_inv f := Equiv.ext f.symm_apply_apply

/-- Independently enumerate the values and all witness correspondences.
The inputs are only finite sets with lookup tests for the witness names. -/
def batch (values : Enumeration Q) (names : ∀ q, Enumeration (W q))
    (eq : ∀ q, DecidableEq (W q)) : Batch (Choice W) where
  objects := recode values ⟨Choice.mk,Choice.value,fun _ => rfl,fun _ => rfl⟩
  arrows x y := @bijections _ _ (names x.value) (names y.value) (eq x.value) (eq y.value)

/-- A specified witness correspondence is in the unfiltered list even when the
subsequent admissibility test will reject it. -/
theorem complete (values : Enumeration Q) (names : ∀ q, Enumeration (W q))
    (eq : ∀ q, DecidableEq (W q)) {x y : Choice W} (f : W x.value ≃ W y.value) :
    f ∈ ((batch values names eq).arrows x y).values :=
  ((batch values names eq).arrows x y).complete f

end Choice

/-- Each entry records the outcomes for every candidate in one deterministic traversal.
Its input position encodes the candidate, so the log does not need model equality. -/
abbrev Block := List (List Check)

/-- The original candidate code is its traversal position. Even when two
different records have identical failures, each has a corresponding entry. -/
theorem Scan.position {A : Type u} {P : A → Prop} (s : Scan P) (e : Enumeration A) (a : A) :
    ∃ i : Fin e.values.length, e.values.get i = a ∧ (s.log e)[i.val]? = some (s.failures a) := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (e.complete a)
  refine ⟨i,hi,?_⟩
  change (e.values.map s.failures)[i.val]? = some (s.failures a)
  rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt]
  exact congrArg (some ∘ s.failures) hi

/-- A run stores every preceding traversal and the final admissibility traversal. -/
structure Run (A : Type u) [Groupoid.{v} A] where
  /-- All successful objects, comparison arrows and their operations. -/
  output : Batch A
  /-- Earlier tests including all failed fixed identifications. -/
  prefixLog : List Block
  /-- Rerunnable final checks. -/
  finalLog : Block
  /-- This final traversal gives the true answer after all preceding filters. -/
  correct : finalLog.all (fun row => !row.isEmpty) = true ↔ IsEmpty A

namespace Run

variable {A : Type u} [Groupoid.{v} A] (d : Run A)

/-- The full ordered certificate, even when a later traversal is empty. -/
def certificate : List Block × Block := (d.prefixLog,d.finalLog)

/-- Replay every earlier check and every final test, requiring exhaustive rejection.
Boolean equality compares the full lists even for large finite catalogues. -/
def replay (log : List Block × Block) : Bool :=
  (log == d.certificate) && log.2.all (fun row => !row.isEmpty)

/-- An externally supplied certificate checks precisely in the absence of a solution
and when all recorded entries coincide with the recomputed ones. -/
theorem replay_iff (log : List Block × Block) :
    d.replay log = true ↔ log = d.certificate ∧ IsEmpty A := by
  rw [replay,Bool.and_eq_true,beq_iff_eq]
  refine and_congr_right fun h => ?_
  rw [h]
  exact d.correct

/-- A failed traversal always yields a verifiable certificate. -/
theorem check_certificate : d.replay d.certificate = true ↔ IsEmpty A :=
  (d.replay_iff _).trans (and_iff_right rfl)

/-- Transfer the check to any independently specified native solution space.
In particular, successful replay excludes all original semantic solutions. -/
theorem native_iff {M : Type w} (e : A ≃ M) (log : List Block × Block) :
    d.replay log = true ↔ log = d.certificate ∧ IsEmpty M := by
  rw [d.replay_iff]
  exact and_congr_right fun _ => ⟨fun h => ⟨fun m => h.false (e.symm m)⟩,
    fun h => ⟨fun a => h.false (e a)⟩⟩

/-- The two output formats of the finite-carrier algorithm. -/
inductive Answer (r : Run A)
  | found (first : A) (all : Batch A)
  | absent (log : List Block × Block) (verified : r.replay log = true)

/-- A finite list inspection returns the full solution data or a replayable exclusion. -/
def solve : Answer d :=
  if h : d.output.objects.values.isEmpty = true then
    .absent d.certificate (d.check_certificate.mpr ⟨fun x => by
      have hm := d.output.objects.complete x
      rw [List.isEmpty_iff.mp h] at hm
      contradiction⟩)
  else .found (d.output.objects.values.head (mt List.isEmpty_iff.mpr h)) d.output

/-- The returned alternative is positive precisely when some solution exists. -/
def Answer.positive {d : Run A} : d.Answer → Bool
  | .found _ _ => true
  | .absent _ _ => false

/-- The outcome is exhaustive in either direction, including the empty-carrier case. -/
theorem solve_iff : d.solve.positive = true ↔ Nonempty A := by
  cases d.solve with
  | found a _ => exact iff_of_true rfl ⟨a⟩
  | absent log h =>
    have none := ((d.replay_iff log).mp h).2
    exact iff_of_false Bool.false_ne_true (fun ⟨x⟩ => none.false x)

/-- Join independent parameter and witness choices and apply all final procedures. -/
def restrict {B : Type b} [Groupoid.{c} B] (a : Batch A) (witnesses : Batch B)
    (d : Restrictions A B) (early : List Block) : Run d.Record where
  output := ⟨d.enumerate a.objects witnesses.objects, d.arrows a.arrows witnesses.arrows⟩
  prefixLog := early
  finalLog := d.objects.scan.log (product a.objects witnesses.objects)
  correct := by
    have h := d.missing_iff a.objects witnesses.objects
    rw [Scan.replay_log] at h
    exact (d.objects.scan.rejects_iff (product a.objects witnesses.objects)).trans h

end Run

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {B : Type b} [Groupoid.{c} B]

/-- For every permitted theory comparison, the certificate records the tests on
every pair of forward and backward function tables. -/
def isoLogs (J : Catalogue I) (x y : L.Node) : List Block :=
  (J.comparisons x.index y.index).values.map fun g =>
    (L.isoScan g x.value y.value).log (L.pairs g)

/-- Either endpoint can be fixed. -/
inductive Side
  | source | target

/-- Select the appropriate projection of the computed changes. -/
def Steps.atSide (S : Steps L P) : Side → (S.Solution ⥤ L.Node)
  | .source => S.sourceFunctor
  | .target => S.targetFunctor

/-- Theorem 23.2 for conditional native changes. Only theory/parameter inputs,
the specified fixed table and pointwise procedures are supplied. -/
def conditional (S : Steps L P) (side : Side) (a : L.Node) (J : Catalogue I)
    (C : Catalogue P) (t : TheoryEquality L) (witnesses : Batch B)
    (d : Restrictions (Conditional (S.atSide side) a) B) : Run d.Record :=
  let F := S.atSide side
  let changes := S.enumerate C
  let fixed : Batch (Conditional F a) :=
    ⟨Conditional.enumerate F a J changes, Conditional.arrows t (Steps.Solution.arrows J C)⟩
  let early := S.scan.log (S.candidates C) ::
    changes.values.flatMap (fun x => isoLogs J (F.obj x) a)
  Run.restrict fixed witnesses d early

/-- The output records of Theorem 23.2 retain all raw entries. Their validity proofs
introduce no new choices into the composition table. -/
private theorem record_ext {A : Type u} [Groupoid.{v} A] {d : Restrictions A B}
    {x y : d.Record} (h : x.data = y.data) : x = y := by
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  change x = y at h
  subst y
  rfl

/-- A native object correspondence also recovers all the independent parameters,
witnesses and their tested conditions. The tests are evaluated on original tables. -/
noncomputable def restrictedObjects {A : Type u} [Groupoid.{v} A] {M : Type r}
    (d : Restrictions A B) (e : A ≃ M) :
    d.Record ≃ {p : M × B // d.objects.valid (e.symm p.1, p.2)} where
  toFun x := ⟨(e x.data.1,x.data.2),by
    change d.objects.valid (e.symm (e x.data.1), x.data.2)
    rw [Equiv.symm_apply_apply]
    exact x.valid⟩
  invFun x := ⟨(e.symm x.val.1,x.val.2),x.property⟩
  left_inv x := record_ext (Prod.ext (e.symm_apply_apply x.data.1) rfl)
  right_inv x := Subtype.ext (Prod.ext (e.apply_symm_apply x.val.1) rfl)

/-- The independent comparison of the fixed endpoint with the designated model. -/
noncomputable abbrev Steps.Fixing (S : Steps L P) (side : Side) (a : L.Node)
    (x : S.Solution) :=
  Σ g : ((S.atSide side).obj x).index ⟶ a.index,
    L.NativeIsos g ((S.atSide side).obj x).value a.value

/-- Replace the computed change by an arbitrary native semantic arrow with
a permitted endpoint isomorphism. No state-map code remains in the first factor. -/
noncomputable def conditionalEquiv (S : Steps L P) (side : Side) (a : L.Node) :
    Conditional (S.atSide side) a ≃
      Σ x : S.Native, S.Fixing side a (S.nativeEquiv.symm x) :=
  (Conditional.allEquiv (S.atSide side) a).trans
    (Equiv.sigmaCongrLeft' (β := S.Fixing side a) S.nativeEquiv)

/-- The complete certificate excludes precisely the conditional native records
that would meet the requested tests after reading their original tables. -/
theorem conditional_replay (S : Steps L P) (side : Side) (a : L.Node) (J : Catalogue I)
    (C : Catalogue P) (t : TheoryEquality L) (witnesses : Batch B)
    (d : Restrictions (Conditional (S.atSide side) a) B) (log : List Block × Block) :
    let r := conditional S side a J C t witnesses d
    r.replay log = true ↔ log = r.certificate ∧
      IsEmpty {p : (Σ x : S.Native, S.Fixing side a (S.nativeEquiv.symm x)) × B //
        d.objects.valid ((conditionalEquiv S side a).symm p.1,p.2)} :=
  (conditional S side a J C t witnesses d).native_iff
    (restrictedObjects d (conditionalEquiv S side a)) log

/-- All comparisons of the restricted records, expressed directly with the original
record isomorphisms and the independently specified witness correspondences. -/
noncomputable def restrictedHom {A : Type u} [Groupoid.{v} A] {M : Type r}
    (d : Restrictions A B) (x y : d.Record) (e : (x.data.1 ⟶ y.data.1) ≃ M) :
    (x ⟶ y) ≃ {p : M × (x.data.2 ⟶ y.data.2) //
      (d.compare x.data y.data).valid (e.symm p.1, p.2)} := by
  refine Equiv.subtypeEquiv (Equiv.prodCongr e (Equiv.refl _)) ?_
  intro f
  change (d.compare x.data y.data).valid f ↔
    (d.compare x.data y.data).valid (e.symm (e f.1), f.2)
  rw [Equiv.symm_apply_apply]

/-- The actual fixed two-fiber of Chapter 8 supplies precisely the conditional comparisons,
after enforcing the supplied comparison and witness conditions. -/
noncomputable def conditionalHom {E : Type r} [Groupoid.{s} E] {F : E ⥤ L.Node}
    {a : L.Node} (d : Restrictions (Conditional F a) B) (x y : d.Record) :
    (x ⟶ y) ≃ {p : (x.data.1.obj ⟶ y.data.1.obj) × (x.data.2 ⟶ y.data.2) //
      (d.compare x.data y.data).valid
        ((Conditional.homEquiv x.data.1 y.data.1).symm p.1, p.2)} :=
  restrictedHom d x y (Conditional.homEquiv _ _)

variable {V : Type t} [Quiver.{z} V] {W : Type k} [Quiver.{l} W]
variable {D : Diagram L P V} {R : HomRel (Paths V)} {K : HomRel (Paths W)}
variable {ι : Shape K ⥤ Shape R}

/-- Theorem 23.2 for fixed diagram completion. The internal rejection log covers
the ambient laws and path relations, every fixed component and every fixed square. -/
def completion (F : D.Fixed ι) (t : D.Tests R) (J : Catalogue I) (C : Catalogue P)
    (eq : TheoryEquality L) (witnesses : Batch B)
    (d : Restrictions F.Solution B) : Run d.Record :=
  let base : Batch F.Solution :=
    ⟨F.enumerate t J C, Diagram.Fixed.Solution.arrows t.graph J C eq⟩
  let component := (t.enumerate C).values.flatMap fun x =>
    F.graph.vertices.values.flatMap fun a => isoLogs J (x.node (atVertex ι a)) (F.values.node a)
  let early := t.scan.log (D.candidates t.graph C) ::
    (component ++ [F.scan.log (F.candidates t J C)])
  Run.restrict base witnesses d early

/-- The permitted actual fixed natural isomorphisms of a given ambient diagram. -/
noncomputable abbrev Diagram.Fixed.Fixing (F : D.Fixed ι) (x : D.Solution R) :=
  Σ g : F.Types x, {α : ι ⋙ x.diagram ≅ F.diagram //
    ∀ a, (α.app (vertex K a)).hom.base = (L.theoryIso (g a).val).hom}

/-- The full object correspondence ranges over original functors on the presented
category and all fixed natural isomorphisms covering permitted comparisons. -/
noncomputable def completionEquiv (F : D.Fixed ι) : F.Solution ≃
    Σ x : D.Native R, F.Fixing ((D.nativeEquiv R).symm x) :=
  F.nativeEquiv.trans (Equiv.sigmaCongrLeft' (β := F.Fixing) (D.nativeEquiv R))

/-- The complete log excludes semantic completions, with all admissibility,
evaluation and parameter requirements and their chosen identifications. -/
theorem completion_replay (F : D.Fixed ι) (t : D.Tests R) (J : Catalogue I)
    (C : Catalogue P) (eq : TheoryEquality L) (witnesses : Batch B)
    (d : Restrictions F.Solution B) (log : List Block × Block) :
    let r := completion F t J C eq witnesses d
    r.replay log = true ↔ log = r.certificate ∧
      IsEmpty {p : (Σ x : D.Native R, F.Fixing ((D.nativeEquiv R).symm x)) × B //
        d.objects.valid ((completionEquiv F).symm p.1,p.2)} :=
  (completion F t J C eq witnesses d).native_iff
    (restrictedObjects d (completionEquiv F)) log

/-- Exact comparison with all arrows in the specified type range of
the original diagram-completion groupoid, retaining witness data. -/
noncomputable def completionHom {F : D.Fixed ι} (d : Restrictions F.Solution B)
    (x y : d.Record) :
    (x ⟶ y) ≃ {p : Diagram.Fixed.Solution.NativeSquare x.data.1 y.data.1 ×
        (x.data.2 ⟶ y.data.2) //
      (d.compare x.data y.data).valid
        ((Diagram.Fixed.Solution.homEquiv x.data.1 y.data.1).symm p.1, p.2)} :=
  restrictedHom d x y (Diagram.Fixed.Solution.homEquiv _ _)

end SHIGURE.FiniteDetermination.Search
