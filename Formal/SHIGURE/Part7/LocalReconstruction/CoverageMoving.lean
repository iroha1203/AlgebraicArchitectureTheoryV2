import Formal.SHIGURE.Part7.LocalReconstruction.CoverageMaps
import Formal.SHIGURE.Part7.LocalReconstruction.CoverageRelative
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeProblemSolutions

/-! # Comparison reports over a moving input (Section 19.6)

## Implementation notes

The reports select a base comparison by graph entries. They do not
name an arrow of the base or select a comparison between the solutions.
Use the native input reading in Theorem 22.5 and restrict its full Hom
correspondence to those entries. This works for incomplete comparison
reports too. Completeness and forward preservation identify a unique
base arrow, even if there are several solution arrows over it.
-/

noncomputable section

universe u b v w m k i j l n r z d

namespace SHIGURE.Reconstruction.Coverage.Native

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges Relative SolutionFamily

variable {T : Theory.{u}} {I : Type d}
  {R : Records.{u+1,u,v,b,w,m} (Model T)}
  (P : Presentation.{u+1,u,v,b,w,m,i,j,l,n} R) (A : Evaluation.{u+1,u,v,b,w,m,k} R)
  (x y : A.Total) (D : Maps.Records I (LocalModel.read x.base) (LocalModel.read y.base))

/-- Positive and negative arrow bits restrict both sides of the Hom equivalence. -/
def overReports :
    {f : x ⟶ y // Maps.Fits D (LocalModel.readHom f.base)} ≃
      {g : (P.reading A (model T).reading).obj x ⟶ (P.reading A (model T).reading).obj y //
        Maps.Fits D g.base} :=
  (P.totalHom A (model T).reading x y).subtypeEquiv (fun _ => Iff.rfl)

/-- Once the reports are complete and valid, every fitting comparison
lies over the unique input arrow selected by the reports. -/
theorem over_unique (h : Cover D) (e : Maps.Valid D) :
    ∃! τ : x.base ⟶ y.base, Maps.Fits D (LocalModel.readHom τ) ∧
      ∀ f : x ⟶ y, Maps.Fits D (LocalModel.readHom f.base) ↔ f.base = τ := by
  obtain ⟨τ,hτ,u⟩ := (Maps.native_iff h).mp e
  refine ⟨τ, ⟨hτ, ?_⟩, fun f hf => u f hf.1⟩
  exact fun f => ⟨u f.base, fun p => p.symm ▸ hτ⟩

/-- Apply the same criterion to any solution family of Theorem 22.5,
including those with further fixed parts. The input is recovered even
if there are no comparisons over it. -/
theorem family_criterion (h : Cover D) :
    let L := P.reading A (model T).reading
    Maps.Valid D ↔ ∃! τ : x.base ⟶ y.base, Maps.Fits D (LocalModel.readHom τ) ∧
      ∀ g : L.obj x ⟶ L.obj y, Maps.Fits D g.base ↔
        ∃! f : x ⟶ y, f.base = τ ∧ L.map f = g := by
  intro L
  refine ⟨fun e => ?_, fun ⟨_,p,_⟩ => p.1.valid h⟩
  obtain ⟨τ,⟨hτ,k⟩,_⟩ := over_unique A x y D h e
  refine ⟨τ,⟨hτ,?_⟩,?_⟩
  · intro g
    obtain ⟨f,⟨b,m⟩,w⟩ := P.unique_lift
      A (model T).reading (x := x) (y := y) g
    change LocalModel.readHom f.base = g.base at b
    change L.map f = g at m
    constructor
    · intro p
      refine ⟨f, ⟨(k f).mp (b.symm ▸ p),m⟩,?_⟩
      rintro l ⟨bl,q⟩
      have eb : l.base = f.base := bl.trans ((k f).mp (b.symm ▸ p)).symm
      exact w l ⟨(congrArg LocalModel.readHom eb).trans b,q⟩
    · rintro ⟨l,⟨b',q⟩,_⟩
      rw [← q]
      exact (k l).mpr b'
  · exact fun _ q => LocalModel.separation (Maps.unique h q.1 hτ)

section MovingRule

variable {S : RuleShape.{r}} (H : Model T → RuleData.{r,b} S)
    [∀ a : Model T, Groupoid.{v} ((H a).Data S.outputType)]
    (M : Pseudofunctor (LocallyDiscrete (Model T)) Cat.{w,m})
    (t : (Problem.tables.{u+1,u,v,b,w,m,k,r} H M).Data)
    (d : ∀ a, RuleFields.{r,b,v,z} (H a))
    (models : ∀ a : Model T, Row.{m,w,n,l} (M.obj ⟨a⟩))

/-- The full graph test on the retained inputs is necessary and sufficient
for unique recovery of the input map and of every fitting solution comparison.
This uses the actual rule, endpoint, realization and evaluation blocks. -/
theorem moving_criterion (x y : (Problem.evaluation H M t).Total)
    {D : Maps.Records I (LocalModel.read x.base) (LocalModel.read y.base)} (h : Cover D) :
    let L := (Problem.presentation H M t d models).reading
      (Problem.evaluation H M t) (model T).reading
    Maps.Valid D ↔ ∃! τ : x.base ⟶ y.base, Maps.Fits D (LocalModel.readHom τ) ∧
      ∀ g : L.obj x ⟶ L.obj y, Maps.Fits D g.base ↔
        ∃! f : x ⟶ y, f.base = τ ∧ L.map f = g :=
  family_criterion (Problem.presentation H M t d models) (Problem.evaluation H M t) x y D h

end MovingRule

end SHIGURE.Reconstruction.Coverage.Native
