import Formal.SHIGURE.Part7.LocalReconstruction.CoverageConditions
import Formal.SHIGURE.Part7.LocalReconstruction.CoverageLaws
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeTestedRows

/-! # Complete records in relative reconstruction (Section 19.6)

Join the admissibility and comparison reports before imposing a specified
fixed part. Keep its actual identification. At a further marked endpoint
join the evaluation graph and membership reports before forming the
conditional fiber. The comparison of Theorem 22.5 applies to all its
objects and all its arrows. The final specialization uses the native
model reconstructed by Proposition 19.14.

## Implementation notes

The fixed part in §19.6 is evaluated on the entire admissible record groupoid. Theorem
22.5 then transports the chosen identification before testing values. Applying the
value test to an unmarked record would exclude evaluations that depend on the fixed
isomorphism.
-/

noncomputable section

universe u v w b c d e i j k l m n r s

namespace SHIGURE.Reconstruction.Coverage

open CategoryTheory CategoryTheory.Limits ConstrainedChanges SemanticChanges Relative Observation

namespace Tests.Valid

variable {X : Type u} [Groupoid.{v} X] {Y : Type w} [Category.{b} Y] [IsGroupoid Y]
  {I : Type i} {J : Type j} {t : Tests I J X} (q : t.Valid)
  (N : X ≌ Y) (names : q.criteria.Renaming N)

/-- The names need to preserve just the tests at the round trip of the
raw inputs. The comparison on admitted records follows. -/
def candidates : q.criteria.Record ≌ (q.criteria.read N).Record :=
  q.criteria.paired N names

variable {K : Type k} [Category.{l} K] {K' : Type m} [Category.{n} K']
  (F : X ⥤ K) (d : K)

/-- The fixed portion may itself be a diagram. The gluing is specified
as an isomorphism to the prescribed diagram. -/
abbrev Fixed := EndpointFiber (q.criteria.underlying ⋙ F) d

/-- Project the marked groupoid to the raw candidates on which the reports were supplied. -/
def underlying : q.Fixed F d ⥤ X :=
  CategoricalPullback.π₁ _ _ ⋙ q.criteria.underlying

variable (M : K ≌ K')

/-- First apply the relative reconstruction at the fixed portion. -/
def fixed :
    q.Fixed F d ≌ Marked.Local (q.candidates N names) M (q.criteria.underlying ⋙ F) d :=
  Marked.equivalence (q.candidates N names) M _ _

/-- Both the prescribed raw reading and the chosen fixed comparison survive the first
pullback. -/
theorem retained (x : q.Fixed F d) :
    ((q.fixed N names F d M).functor.obj x).fst.data = N.functor.obj x.fst.data ∧
      ((q.fixed N names F d M).functor.obj x).iso =
        M.functor.mapIso ((q.criteria.underlying ⋙ F).mapIso
          ((q.candidates N names).unitIso.symm.app x.fst) ≪≫ x.iso) :=
  ⟨rfl,Marked.mark _ _ _ _ _⟩

/-- Both graphs in a local report return on the actual assembled candidate.
The inverse uses the given name comparison on its underlying data. -/
theorem restored (x : Marked.Local (q.candidates N names) M (q.criteria.underlying ⋙ F) d) :
    let y := (q.fixed N names F d M).inverse.obj x
    y.fst.data = N.inverse.obj x.fst.data ∧
      M.functor.map y.iso.hom = x.iso.hom ∧ M.functor.map y.iso.inv = x.iso.inv :=
  ⟨rfl, Marked.assemble_mark (q.candidates N names) M _ _ x⟩

/-- The given raw and model comparisons recover every arrow over the fixed identification. -/
theorem all_comparisons (x y : q.Fixed F d) :
    Function.Bijective (fun f : x ⟶ y => (q.fixed N names F d M).functor.map f) :=
  (q.fixed N names F d M).fullyFaithfulFunctor.homEquiv.bijective

end Tests.Valid

namespace Values.Valid

variable {X : Type u} [Groupoid.{v} X] {Y : Type w} [Groupoid.{b} Y]
  {B : Type c} [Category.{d} B] {B' : Type r} [Category.{s} B']
  {E : Type e} {I : Type i} {J : Type j} (F : X ⥤ B) (a : B)
  {V : Values I J (EndpointFiber F a) E} (h : V.Valid)

/-- The actual conditional data of Chapter 8, with the joined
evaluation and the independently joined allowed set. -/
abbrev Solutions := ConditionalFiber F a h.tables.evaluation h.tables.allowed

variable (H : X ≌ Y) (N : B ≌ B')

/-- Re-evaluate assembled marked records, before selecting local solutions. -/
abbrev Local := Evaluated.Local (Marked.assembly H N F a) h.tables.evaluation h.tables.allowed

/-- Theorem 22.5, specialized to the complete evaluation reports. -/
def comparison : h.Solutions F a ≌ h.Local F a H N :=
  (Evaluated.equivalence (Marked.reading H N F a) (Marked.assembly H N F a)
    (Marked.restore H N F a) h.tables.evaluation h.tables.allowed (Marked.recover H N F a)).symm

/-- The condition on the evaluation graph, membership in V and both
data projections are preserved. -/
theorem evaluated (x : h.Solutions F a) :
    V.At x.fst x.snd.as.val ∧ Seen V.membership x.snd.as.val True ∧
      ((h.comparison F a H N).functor.obj x).fst = (Marked.reading H N F a).obj x.fst ∧
      ((h.comparison F a H N).functor.obj x).snd.as.val = x.snd.as.val :=
  ⟨(h.graph_iff _ _).mpr (Discrete.eq_of_hom x.iso.hom),
    (h.allowed _).mp x.snd.as.property,rfl,rfl⟩

/-- The evaluation pullback also preserves and reflects all arrows between the specified
solutions. -/
theorem all_comparisons (x y : h.Solutions F a) :
    Function.Bijective (fun f : x ⟶ y => (h.comparison F a H N).functor.map f) :=
  (h.comparison F a H N).fullyFaithfulFunctor.homEquiv.bijective

end Values.Valid

namespace Native

variable (T : Theory.{u})

/-- Native model and change readings require no additional comparison
or extra assumption on changes of name. -/
def model : Row (Model T) := Row.ofIso (LocalModel.modelIso T)

/-- The native model isomorphism of Theorem 22.2 gives literal recovery on models. -/
theorem exact_model : (model T).reading.functor ⋙ (model T).reading.inverse = 𝟭 _ :=
  Row.ofIso_recovery (LocalModel.modelIso T)

/-- Use the actual ordinary change groupoid for the relative comparison of §19.6. -/
def changes := (model T).changes.exactReading ((model T).changes_recovery (exact_model T))

variable {T} {I : Type i} {J : Type j} {t : Tests I J (ChangeGroupoid (Model T))} (q : t.Valid)
  {K : Type k} [Category.{l} K] {K' : Type m} [Category.{n} K']
  (F : ChangeGroupoid (Model T) ⥤ K) (d : K) (M : K ≌ K')

/-- All recorded changes, before marking the input endpoint. -/
def records :=
  q.fixed (changes T)
    (Row.exact_renaming q.criteria (model T).changes ((model T).changes_recovery (exact_model T)))
    F d M

variable (p : EndpointChoice)

/-- Either endpoint of a semantic change may serve as the input projection. -/
abbrev endpoint := q.underlying F d ⋙ p.functor (Model T)

variable {R : Frame T.signature} {L : Type w} (P : L → Observation.Presentation R)
  (z : Names R) (h : Full (reports P z)) (g : Structural (reports P z))
  (laws : ∀ n, checks (reports P z) (T.law n))

/-- The fixed input is assembled from the covered primitive entries. -/
def input : ModelGroupoid (Model T) := Core.mk (tables P z h g laws).assemble

/-- The model assembled from compatible reports reads back to the specified local input. -/
theorem input_read :
    (model T).reading.functor.core.obj (input P z h g laws) = Core.mk (tables P z h g laws) :=
  congrArg Core.mk (LocalModel.read_assemble _)

variable {E : Type e} {A : Type r} {C : Type s}
  {V : Values A C (EndpointFiber (endpoint q F d p) (input P z h g laws)) E} (v : V.Valid)

/-- The conditional fiber at the recovered model is equivalent to the one
computed from the corresponding fixed part, admissibility, evaluation
and membership reports. This includes all witness and mark comparisons. -/
def solutions :
    v.Solutions (endpoint q F d p) (input P z h g laws) ≌
      v.Local (endpoint q F d p) (input P z h g laws) (records q F d M) (model T).reading.core :=
  v.comparison _ _ (records q F d M) (model T).reading.core

/-- The reference test is independent of the required Laws. With both
checks in force, the marked input is the unique actual completion and
the relative comparison recovers every arrow above it. -/
theorem recovered (references : ∀ i, h.world g z ∈ (P i).background)
    (x y : v.Solutions (endpoint q F d p) (input P z h g laws)) :
    (∃! a : World R, a.slot = z ∧ a ∈ (union P).Comp) ∧
    (input P z h g laws).of.obj = (h.world g z).model ∧
    Function.Bijective (fun f : x ⟶ y => (solutions q F d M p P z h g laws v).functor.map f) :=
  ⟨(completion_iff P z h).mp ⟨g,references⟩,(h.model g z).symm,
    v.all_comparisons _ _ (records q F d M) (model T).reading.core x y⟩

end Native

end SHIGURE.Reconstruction.Coverage
