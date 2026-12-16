import Formal.SHIGURE.Part4.Ariadne.AssemblyCharts
import Formal.SHIGURE.Part4.Ariadne.AssemblyRead
import Formal.SHIGURE.Part4.Ariadne.GapExample
import Formal.SHIGURE.Part4.Ariadne.PartitionExample

/-! # Distinct repairs at one public value in Theorem 11.7

The face equates the two loop operations. Both loops are internal on
the one-member cover, so only the kernel coordinate in (11.9) can
distinguish different choices of their common label.
-/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Assembly
universe u
variable (k : Type u) [Field k]

/-- Both loops are always allowed, and the fixed subpresentation is empty. -/
def hiddenLayout : Layout cells where
  P := freeLayout.P
  candidates := ∅
  outside _ h := False.elim h

/-- Generate the chart for the whole presentation with no external edges. -/
def hiddenChart : Chart k hiddenLayout (frame (1 : Multiplicative k)) := by
  letI := scalar_finite k
  exact generate k (scalar_linear k) hiddenLayout (frame (1 : Multiplicative k))
    (fun _ h => False.elim h) CellExample.cells_isFinite (Closed.whole cells) ∅

/-- The single chart covers every cell and uses the actual outside occurrences. -/
theorem hidden_cover :
    let U := fun _ : Unit => (hiddenChart k).U
    Closed.FiniteCover U ∧ ∀ i, Partition.external U {i} = (hiddenChart k).O := by
  intro U
  refine ⟨⟨inferInstance, fun _ => ⟨(), trivial⟩, fun _ => ⟨(), trivial⟩,
    fun _ => ⟨(), trivial⟩, fun _ => ⟨(), trivial⟩⟩, ?_⟩
  intro i
  ext d
  rw [Partition.mem_external_singleton_iff]
  exact ⟨fun ⟨j, h, _⟩ => (h (Subsingleton.elim j i)).elim, fun h => False.elim h⟩

/-- The public relation has at most one element since every edge is internal. -/
theorem hidden_public_eq (p q : (hiddenChart k).Obj) : p.point.1 = q.point.1 := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext d
  have hd : d.val ∉ Partition.publicEdges hiddenLayout ∅ :=
    Partition.exclusive hiddenLayout ∅ d.val ⟨⟨fun h => h, fun h => h⟩, fun h => h⟩
  exact (p.point.1.val.property d hd).trans (q.point.1.val.property d hd).symm

/-- Encode the actual repair with the same label on both loops. -/
def hiddenPoint (a : k) : (hiddenChart k).Obj :=
  (hiddenChart k).put.obj (constantLoops (Multiplicative.ofAdd a))

/-- Reading either operation after decoding recovers its group element. -/
theorem hidden_op (a : k) (d : Edge (Quiver.SingleObj Bool)) :
    ((hiddenChart k).get.obj (hiddenPoint k a)).op d = Multiplicative.ofAdd a :=
  congrArg (fun A : LocalRepair (frame (1 : Multiplicative k)) freeLayout.P
    (Closed.whole cells) => A.op d)
    ((hiddenChart k).get_put (constantLoops (Multiplicative.ofAdd a)))

/-- The kernel coordinate alone distinguishes all common labels on this cover. -/
theorem hidden_kernel_iff (a b : k) :
    (hiddenPoint k a).point.2 = (hiddenPoint k b).point.2 ↔ a = b := by
  constructor
  · intro h
    have he : hiddenPoint k a = hiddenPoint k b :=
      Fiber.Object.ext (Prod.ext (hidden_public_eq k (hiddenPoint k a) (hiddenPoint k b)) h)
    have hop := congrArg (fun p : (hiddenChart k).Obj =>
      ((hiddenChart k).get.obj p).op (loopName false)) he
    dsimp only at hop
    rw [hidden_op, hidden_op] at hop
    exact congrArg (Multiplicative.toAdd : Multiplicative k → k) hop
  · rintro rfl
    rfl

/-- Over every field the labels one and zero give different repairs at the same
public value, so discarding the internal kernel loses solutions. -/
theorem hidden_distinct :
    (hiddenPoint k 1).point.1 = (hiddenPoint k 0).point.1 ∧
      (hiddenPoint k 1).point.2 ≠ (hiddenPoint k 0).point.2 :=
  ⟨hidden_public_eq k (hiddenPoint k 1) (hiddenPoint k 0),
    mt (hidden_kernel_iff k 1 0).mp one_ne_zero⟩

end SHIGURE.Ariadne.ReferenceExample
