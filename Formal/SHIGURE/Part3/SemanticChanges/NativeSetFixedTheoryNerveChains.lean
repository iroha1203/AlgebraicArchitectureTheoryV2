import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryChanges
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveBase

/-! # Original fixed Set models and maps in every nerve degree

An adjacent arrow is generated from its original interpretation index and
its lawful variable-sort family. The nerve uses the actual total category.
Every long-edge comparison reads the two original endpoint isomorphisms
and recovers the entire comparison arrow.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory

open CategoryTheory LiteralMixed

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable (I : J ⥤ ClosedFixedTheory K) (D : Structure K)

/-- A sequence of original fixed endpoint models and raw lawful maps sharing
the specified intermediate models. -/
structure RawChain (n : ℕ) where
  /-- Original allowed theory index at every vertex. -/
  index : Fin (n + 1) → J
  /-- Original fixed-vocabulary model at every vertex. -/
  model (i : Fin (n + 1)) : (I.obj (index i)).fixedModels D
  /-- Original quotient interpretation index of each adjacent edge. -/
  translation (i : Fin n) : index i.castSucc ⟶ index i.succ
  /-- All original primitive variable maps satisfying the preservation laws. -/
  maps (i : Fin n) :
    LawfulVariableMaps (I.map (translation i)) D (model i.castSucc) (model i.succ)

namespace RawChain

variable {I D} {n : ℕ} (X : RawChain I D n)

/-- The actual endpoint retains both its original index and fixed model. -/
def vertex (i : Fin (n + 1)) : TotalCategory (semantics I D) :=
  ⟨X.index i, X.model i⟩

/-- Each complete raw adjacent change retains its independent original data. -/
def rawEdge (i : Fin n) : RawChange I D :=
  ⟨X.index i.castSucc, X.index i.succ, X.translation i,
    X.model i.castSucc, X.model i.succ, X.maps i⟩

/-- Changed theory indices and lawful, possibly noninvertible state maps
generate a chain in the original total category in every degree. -/
def toNerve : ChangeNerveGroupoid (TotalCategory (semantics I D)) n :=
  ⟨ComposableArrows.mkOfObjOfMapSucc X.vertex (fun i => (arrow I D (X.rawEdge i)).hom)⟩

/-- Evaluation returns the original vertex at every position. -/
theorem toNerve_vertex (i : Fin (n + 1)) :
    X.toNerve.of.obj i = X.vertex i := rfl

/-- The entire adjacent state map is the one generated from the original raw edge. -/
theorem toNerve_adjacent (i : Fin n) :
    changeNerveEdge X.toNerve i.castSucc i.succ
      (by exact Nat.le_succ i.val) = (arrow I D (X.rawEdge i)).hom := by
  change (ComposableArrows.mkOfObjOfMapSucc X.vertex (fun q => (arrow I D (X.rawEdge q)).hom)).map'
    i.val (i.val + 1) = _
  exact ComposableArrows.mkOfObjOfMapSucc_map_succ X.vertex
    (fun q => (arrow I D (X.rawEdge q)).hom) i.val i.isLt

end RawChain

variable {I D} {n : ℕ}

/-- Every original nerve long edge has its full raw fixed-theory readback. -/
def nerveRawEdge (X : ChangeNerveGroupoid (TotalCategory (semantics I D)) n)
    (i l : Fin (n + 1)) (hil : i ≤ l) : RawChange I D :=
  (rawArrowEquiv I D).symm (Arrow.mk (changeNerveEdge X i l hil))

/-- Reading any edge and evaluating it recovers the entire semantic arrow. -/
theorem nerveRawEdge_arrow (X : ChangeNerveGroupoid (TotalCategory (semantics I D)) n)
    (i l : Fin (n + 1)) (hil : i ≤ l) :
    arrow I D (nerveRawEdge X i l hil) = Arrow.mk (changeNerveEdge X i l hil) :=
  (rawArrowEquiv I D).apply_symm_apply _

/-- Readback gives the complete original primitive family and its laws. -/
theorem RawChain.toNerve_adjacent_readback (X : RawChain I D n) (i : Fin n) :
    nerveRawEdge X.toNerve i.castSucc i.succ (by exact Nat.le_succ i.val) = X.rawEdge i := by
  unfold nerveRawEdge
  rw [X.toNerve_adjacent, Arrow.mk_eq]
  exact (rawArrowEquiv I D).symm_apply_apply (X.rawEdge i)

/-- All chain comparisons yield both independent theory/state isomorphisms
and the actual comparison square on every long edge. -/
def nerveLongComparison {X Y : ChangeNerveGroupoid (TotalCategory (semantics I D)) n}
    (a : X ⟶ Y) (i l : Fin (n + 1)) (hil : i ≤ l) :
    TotalComparison (semantics I D) (changeNerveEdge X i l hil) (changeNerveEdge Y i l hil) :=
  TotalComparison.ofArrowIso
    (Arrow.isoMk (a.iso.app i) (a.iso.app l) (changeNerveEdge_comparison a i l hil).symm)

/-- The full comparison isomorphism is recovered at every pair of vertices. -/
theorem nerveLongComparison_recovery
    {X Y : ChangeNerveGroupoid (TotalCategory (semantics I D)) n}
    (a : X ⟶ Y) (i l : Fin (n + 1)) (hil : i ≤ l) :
    (nerveLongComparison a i l hil).toArrowIso =
      Arrow.isoMk (a.iso.app i) (a.iso.app l) (changeNerveEdge_comparison a i l hil).symm :=
  TotalComparison.toArrowIso_ofArrowIso _

end SHIGURE.SemanticChanges.NativeSetFixedTheory
