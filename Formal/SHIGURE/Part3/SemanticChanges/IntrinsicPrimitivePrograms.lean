import Formal.SHIGURE.Part3.SemanticChanges.CanonicalPrimitiveInterpretations
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPrimitiveReadout
import Formal.SHIGURE.Part3.SemanticChanges.WrittenStagePrograms

/-!
# Typed meanings of the original selected programs

Construction 7.5 uses the target model's single evaluation of each written
term and formula. A totality proof supplies a value at the identity. A
presentation supplies a generic input of a formula, and the two domain
inclusions identify the partial term's graph on that same presentation.

## Implementation notes

A successful fold distinguishes an available computation with empty domain
from unavailable syntax. A displayed mono retains the particular object on
which the partial value is required. The value arrow is recovered by
evaluation at its generic input.
-/

open CategoryTheory

universe u v w t h d hp dp

namespace SHIGURE.SemanticChanges.CanonicalPrimitive

open ProgramTerm ActualPrimitivePredicate

namespace Intrinsic

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
variable {r : StructureRule.{u,v,w,t,h,d} S C O} {B : O}
variable (M : WrittenStage.Mode.{u,v,w,t,h,d,hp,dp} r B)
variable {Γ : List S.SortType} {s : S.SortType}

/-- The identity input of an available written computation supplies its total arrow. -/
def Total (t : Term S Γ s) (f : Input r B Γ ⟶ SortObject r B s) : Prop :=
  ∃ g : StageValue (Input r B Γ) (SortObject r B s),
    WrittenStage.foldTerm M t (WrittenStage.View.actual r B Γ) = some g ∧ g.holds (𝟙 _) f

/-- The displayed subobject presents the sieve computed from the original formula. -/
def Predicate (p : Formula S Γ) (m : MonoOver (Input r B Γ)) : Prop :=
  WrittenStage.foldFormula M p (WrittenStage.View.actual r B Γ) = some (StageValue.monoSieve m)

/-- At the generic input of an actual displayed domain the original term has the
indicated value. Every defined input factors through this same mono. -/
def Guarded (t : Term S Γ s) (m : MonoOver (Input r B Γ)) (v : (m : r.Ambient) ⟶ SortObject r B s) : Prop :=
  ∃ g : StageValue (Input r B Γ) (SortObject r B s),
    WrittenStage.foldTerm M t (WrittenStage.View.actual r B Γ) = some g ∧
      g.holds m.arrow v ∧ g.domain ≤ StageValue.monoSieve m

variable {M}

/-- The total arrow represents the selected computation on every generalized input. -/
theorem Total.holds_iff {t : Term S Γ s} {f} (hf : Total M t f)
    {g : StageValue (Input r B Γ) (SortObject r B s)}
    (hg : WrittenStage.foldTerm M t (WrittenStage.View.actual r B Γ) = some g)
    {Z : r.Ambient} (x : Z ⟶ Input r B Γ) (y : Z ⟶ SortObject r B s) :
    g.holds x y ↔ x ≫ f = y := by
  obtain ⟨g', hg', h⟩ := hf
  have he : g' = g := Option.some.inj (hg'.symm.trans hg)
  subst g'
  have hx : g.holds x (x ≫ f) := by simpa only [Category.comp_id] using g.restrict h x
  exact ⟨g.functional hx, fun hy => hy ▸ hx⟩

/-- One fixed evaluation of the original syntax determines at most one total arrow. -/
theorem Total.unique {t : Term S Γ s} {f f'} (hf : Total M t f) (hf' : Total M t f') : f = f' := by
  obtain ⟨g, hg, h⟩ := hf'
  simpa only [Category.id_comp] using (hf.holds_iff hg (𝟙 _) f').mp h

/-- The two generic-input conditions recover the entire graph, including its domain. -/
theorem Guarded.holds_iff {t : Term S Γ s} {m v} (hv : Guarded M t m v)
    {g : StageValue (Input r B Γ) (SortObject r B s)}
    (hg : WrittenStage.foldTerm M t (WrittenStage.View.actual r B Γ) = some g)
    {Z : r.Ambient} (x : Z ⟶ Input r B Γ) (y : Z ⟶ SortObject r B s) :
    g.holds x y ↔ StageGraph m v x y := by
  obtain ⟨g', hg', h, factor⟩ := hv
  have he : g' = g := Option.some.inj (hg'.symm.trans hg)
  subst g'
  constructor
  · intro hy
    obtain ⟨k, hk⟩ := factor _ ⟨y, hy⟩
    refine ⟨k, hk, g.functional ?_ hy⟩
    rw [← hk]
    exact g.restrict h k
  · rintro ⟨k, rfl, rfl⟩
    exact g.restrict h k

variable (M)

/-- Totality of the original fold on its identity input, as required for a total
or quantity declaration. The same condition applies to terms using partial operations. -/
structure TotalProgram (t : Term S Γ s) where
  /-- The value graph returned by the mode. -/
  graph : StageValue (Input r B Γ) (SortObject r B s)
  /-- The mode evaluated this original syntax at its actual target input. -/
  evaluated : WrittenStage.foldTerm M t (WrittenStage.View.actual r B Γ) = some graph
  /-- The interpretation defines a value on the identity input. -/
  defined : graph.domain (𝟙 _)

/-- An available original formula and its displayed generic input. -/
structure PredicateProgram (p : Formula S Γ) where
  /-- The sieve returned by the evaluation. -/
  sieve : Sieve (Input r B Γ)
  /-- The mode evaluated the selected formula. -/
  evaluated : WrittenStage.foldFormula M p (WrittenStage.View.actual r B Γ) = some sieve
  /-- The selected mono presents precisely these generalized inputs. -/
  presentation : StageValue.DomainPresentation sieve

/-- The two definedness directions on the designated guard of a partial declaration. -/
structure PartialProgram (t : Term S Γ s) (guard : Sieve (Input r B Γ)) where
  /-- The evaluated value graph of the original term. -/
  graph : StageValue (Input r B Γ) (SortObject r B s)
  /-- The mode's computation on this particular term. -/
  evaluated : WrittenStage.foldTerm M t (WrittenStage.View.actual r B Γ) = some graph
  /-- Every input in the designated guard has a value. -/
  forward : guard ≤ graph.domain
  /-- Every input with a value belongs to the designated guard. -/
  backward : graph.domain ≤ guard

variable {M}

/-- Read off the total arrow of Construction 7.5 from the actual computation. -/
noncomputable def TotalProgram.read {t : Term S Γ s} (p : TotalProgram M t) :
    {f // Total M t f} :=
  ⟨p.graph.totalValue p.defined, p.graph, p.evaluated, Classical.choose_spec p.defined⟩

/-- The chosen representative gives the same sieve as the mode's formula computation. -/
def PredicateProgram.read {p : Formula S Γ} (c : PredicateProgram M p) :
    {m // Predicate M p m} := by
  refine ⟨c.presentation.mono, c.evaluated.trans (congrArg some ?_)⟩
  ext Z x
  exact c.presentation.mem_iff x

/-- Compute the partial value by evaluating the original term at the generic
input of the chosen guard presentation. -/
noncomputable def PartialProgram.read {t : Term S Γ s} {p : Sieve (Input r B Γ)}
    (c : PartialProgram M t p) (m : StageValue.DomainPresentation p) :
    {f // Guarded M t m.mono f} := by
  refine ⟨c.graph.valueOn m c.forward, c.graph, c.evaluated, Classical.choose_spec (c.forward _ m.generic), ?_⟩
  exact fun _ x hx => (m.mem_iff x).mp (c.backward _ hx)

end Intrinsic

variable {S T : Theory.{u}} {C : Cat.{v,w}} {O : Type t}

/-- The selected primitive translations evaluated by a single mode at this target model.
Only their successful evaluations, totality and predicate presentations are required. -/
structure IntrinsicProgramRealization (r : StructureRule.{u,v,w,t,h,d} T.signature C O)
    (i : Interpretation S T) (B : O) where
  /-- All five families use this same fixed evaluator. -/
  structural : WrittenStage.Mode.{u,v,w,t,h,d,hp,dp} r B
  /-- Original computations for the translated total declarations. -/
  totalProgram (f : S.signature.Total) : Intrinsic.TotalProgram structural (i.translation.operation (.total f))
  /-- Original computations for the translated relations. -/
  relationProgram (s : S.signature.Rel) : Intrinsic.PredicateProgram structural (i.translation.relation s)
  /-- Original computations for the displayed partial domains. -/
  domainProgram (p : S.signature.Partial) : Intrinsic.PredicateProgram structural (i.translation.partialDomain p)
  /-- The translated partial term uses exactly its displayed guard. -/
  partialProgram (p : S.signature.Partial) :
    Intrinsic.PartialProgram structural (i.translation.operation (.partialOp p)) (domainProgram p).sieve
  /-- Original computations for the translated quantities. -/
  quantityProgram (q : S.signature.Quantity) : Intrinsic.TotalProgram structural (i.translation.operation (.quantity q))

namespace IntrinsicProgramRealization

variable {r : StructureRule.{u,v,w,t,h,d} T.signature C O} {i : Interpretation S T} {B : O}
variable (p : IntrinsicProgramRealization r i B)

/-- Construction 7.5's total arrow on the original target input. -/
noncomputable def total (f : S.signature.Total) := (p.totalProgram f).read

/-- The displayed satisfaction locus of the translated relation. -/
def relation (s : S.signature.Rel) := (p.relationProgram s).read

/-- The translated guard on which the partial operation is defined. -/
def domain (f : S.signature.Partial) := (p.domainProgram f).read

/-- The computed value on precisely the displayed guard of this declaration. -/
noncomputable def partialValue (f : S.signature.Partial) :=
  (p.partialProgram f).read (p.domainProgram f).presentation

/-- Construction 7.5's quantity evaluated on its actual input. -/
noncomputable def quantity (q : S.signature.Quantity) := (p.quantityProgram q).read

/-- An interpretation with no source primitives has no selected evaluation obligations. -/
def ofEmpty (r : StructureRule.{u,v,w,t,h,d} T.signature C O)
    (i : Interpretation S T) (B : O) [IsEmpty S.signature.Total] [IsEmpty S.signature.Rel]
    [IsEmpty S.signature.Partial] [IsEmpty S.signature.Quantity] :
    IntrinsicProgramRealization.{u,v,w,t,h,d,hp,dp} r i B where
  structural := WrittenStage.Mode.ordered (Intrinsic.ordered r B)
  totalProgram f := isEmptyElim f
  relationProgram s := isEmptyElim s
  domainProgram p := isEmptyElim p
  partialProgram p := isEmptyElim p
  quantityProgram q := isEmptyElim q

end IntrinsicProgramRealization

end SHIGURE.SemanticChanges.CanonicalPrimitive
