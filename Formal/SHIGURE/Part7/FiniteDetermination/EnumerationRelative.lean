import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAlgorithm
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationRealization
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeChanges
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeDiagrams

/-! # Theorem 23.2 in the relative tables of Theorem 22.5

Read the actual endpoint and completion groupoids by the native total
model comparison. Theories and their permitted comparisons are retained
literally. A local comparison is specified directly by its local square
and the equations on the underlying interpretations. All parameter and
witness restrictions can then be applied to the very same finite output.

## Implementation notes

Theorem 22.5 supplies the equivalence on fixed data independently of any finiteness
assumptions. Use its fully faithful functor on the semantic outputs of Theorem 23.2.
Running a new search for locally isomorphic representatives would require an
additional finite choice of names.
-/

noncomputable section

universe u v w r s t z k l b c

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation Labeling Presentation ConstrainedChanges SemanticChanges
open SHIGURE.Reconstruction

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {B : Type b} [Groupoid.{c} B]

namespace Conditional

variable {S : Steps L P} {D : S.Solution ⥤ L.Node}
  (p : EndpointChoice) (e : D ⋙ Node.native L = S.native ⋙ p.functor TotalModel.{u})

/-- Every computed object is read in the actual local endpoint fiber,
including the graphs of both directions of its fixed comparison. -/
def tables (a : L.Node) : Conditional D a ⥤
    EndpointFiber (p.functor Translated.Total.{u}) (Core.mk (Translated.reading.obj a.obj)) :=
  actualFunctor (S := S) (D := D) (p.functor _) e a ⋙ Relative.Changes.fixed Translated.reading p _

variable {a : L.Node} (x y : Conditional D a)

/-- All local endpoint comparisons whose two interpretations are the
indicated permitted type comparison. Different names remain distinguishable. -/
abbrev LocalSquare :=
  Σ g : x.step.raw.tag ⟶ y.step.raw.tag, {q : (tables p e a).obj x ⟶ (tables p e a).obj y //
    q.fst.iso.hom.left.base = (L.theoryIso (S.src.map g)).hom ∧
    q.fst.iso.hom.right.base = (L.theoryIso (S.tgt.map g)).hom}

/-- No reconstruction search is needed at the level of local Hom sets.
The full endpoint correspondence reads the same two theory arrows. -/
def localSquares : (x ⟶ y) ≃ LocalSquare p e x y := by
  let N := Cat.equivOfIso Translated.totalIso.{u}
  let Z := Relative.Changes.fixed N.functor p (Core.mk a.obj)
  letI : Z.IsEquivalence := Relative.Changes.fixed_isEquivalence N p (Core.mk a.obj)
  let h : (actual (S := S) (D := D) (p.functor _) e x ⟶ actual (S := S) (D := D) (p.functor _) e y) ≃
      ((tables p e a).obj x ⟶ (tables p e a).obj y) :=
    Z.asEquivalence.fullyFaithfulFunctor.homEquiv
  exact (actualSquares (S := S) (D := D) (p.functor _) e x y).trans
    (Equiv.sigmaCongrRight fun _ => h.subtypeEquiv (fun _ => Iff.rfl))

/-- For a fixed endpoint the recovered square is precisely the comparison obtained from the
local reading functor. -/
theorem localSquares_val (f : x ⟶ y) :
    (localSquares p e x y f).2.val = (tables p e a).map f := rfl

/-- The original verification of witness, parameter and comparison tests
is imposed on the reconstructed primitive entries. -/
def tested (d : Restrictions (Conditional D a) B) (x y : d.Record) :
    (x ⟶ y) ≃ {q : LocalSquare p e x.data.1 y.data.1 × (x.data.2 ⟶ y.data.2) //
      (d.compare x.data y.data).valid
        ((localSquares p e x.data.1 y.data.1).symm q.1,q.2)} :=
  restrictedHom d x y (localSquares p e _ _)

end Conditional

namespace Diagram.Fixed.Solution

variable {V : Type t} [Quiver.{z} V] {W : Type k} [Quiver.{l} W]
variable {D : Diagram L P V} {R : HomRel (Paths V)} {K : HomRel (Paths W)}
variable {ι : Shape K ⥤ Shape R} (F : D.Fixed ι)

/-- All fixed components and all ordinary generator edges are read by
the postcomposition functor of Chapter 8. -/
def tables : F.Solution ⥤ DiagramCompletion ι (F.diagram ⋙ Translated.reading) :=
  native F ⋙ diagramCompletionPostcompose ι F.diagram Translated.reading

variable {F} (x y : F.Solution)

/-- The comparison condition is stated on the actual local diagram. -/
abbrev LocalSquare :=
  Σ g : x.raw.ambient.raw.tag ⟶ y.raw.ambient.raw.tag, {q : (tables F).obj x ⟶ (tables F).obj y //
    ∀ a : V, (q.fst.iso.app (vertex R a)).hom.base = (L.theoryIso ((D.index a).map g)).hom}

/-- The specified type ranges are retained at every generated vertex. -/
def localSquares : (x ⟶ y) ≃ LocalSquare x y := by
  let N := Cat.equivOfIso Translated.totalIso.{u}
  let Z := diagramCompletionPostcompose ι F.diagram N.functor
  letI : Z.IsEquivalence := Relative.Diagrams.postcompose_isEquivalence ι F.diagram N
  let h : (x.obj ⟶ y.obj) ≃ ((tables F).obj x ⟶ (tables F).obj y) :=
    Z.asEquivalence.fullyFaithfulFunctor.homEquiv
  exact (homEquiv x y).trans
    (Equiv.sigmaCongrRight fun _ => h.subtypeEquiv (fun _ => Iff.rfl))

/-- For a completion the square over the designated subdiagram is the map of the original
comparison. -/
theorem localSquares_val (f : x ⟶ y) :
    (localSquares x y f).2.val = (tables F).map f := rfl

/-- Witness restrictions on completions recover the entire local
comparison set over the permitted type names. -/
def tested (d : Restrictions F.Solution B) (x y : d.Record) :
    (x ⟶ y) ≃ {q : LocalSquare x.data.1 y.data.1 × (x.data.2 ⟶ y.data.2) //
      (d.compare x.data y.data).valid ((localSquares x.data.1 y.data.1).symm q.1,q.2)} :=
  restrictedHom d x y (localSquares _ _)

end Diagram.Fixed.Solution

end SHIGURE.FiniteDetermination.Search
