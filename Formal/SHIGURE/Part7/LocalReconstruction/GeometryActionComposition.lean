import Formal.SHIGURE.Part7.LocalReconstruction.GeometryActionTables

/-! # Finite evaluations of composite actual-action queries (Example 22.2b)

## Implementation notes

A single value of the input triple suffices at each active pair of names.
Trace two backward entries, apply the supplied function once and trace two
forward entries. The last entry need not be true. In particular these
formulas give a finite test even when the space of possible intermediate
triples is infinite. For an inactive pair, the two name tests already
suffice by `ActionBlock.names`.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry.RealMap

variable {C D J : Type u} {U : RealTypes C} {V : RealTypes D} {W : RealTypes J}
  {f : C → D} {b : D → J}

section

variable {P Q R S T H : Type u}

/-- The four primitive carrier queries computing one bit of a conjugate. -/
private theorem chain_iff (p : (Rows.bijection P Q).Data) (q : (Rows.bijection Q R).Data)
    (r : (Rows.bijection S T).Data) (s : (Rows.bijection T H).Data)
    (g : P → S) {x : P} {v : Q} {y : R} {w : T} (z : H)
    (hv : q.val.2.graph () y v) (hx : p.val.2.graph () v x)
    (hw : r.val.1.graph () (g x) w) :
    (Rows.bijection T H).assemble s ((Rows.bijection S T).assemble r
      (g (((Rows.bijection P Q).assemble p).symm (((Rows.bijection Q R).assemble q).symm y)))) =
      z ↔ s.val.1.graph () w z := by
  rw [(Rows.bijection_backward q v y).1 hv, (Rows.bijection_backward p x v).1 hx,
    (Rows.bijection_forward r _ w).1 hw, Rows.bijection_forward]

end

variable (d : (rows .explicit f U V).Data) (e : (rows .explicit b V W).Data)
  (t : (((rows .explicit f U V).assemble d).comp
    ((rows .explicit b V W).assemble e)).actionTables.Data)
  {i j : C} (g : FiberArrow U i j)

/-- A composite support bit depends on two inverse and two forward slots. -/
theorem support_comp_graph {x : U.Support i} {v : V.Support (f i)} {y : W.Support ((b ∘ f) i)}
    {w : V.Support (f j)} (z : W.Support ((b ∘ f) j))
    (hv : (e.1 (f i)).val.2.graph () y v) (hx : (d.1 i).val.2.graph () v x)
    (hw : (d.1 j).val.1.graph () (g.support x) w) :
    ((t i j g).val.1 ((b ∘ f) i) ((b ∘ f) j)).value (y, z) ↔
      (e.1 (f j)).val.1.graph () w z := by
  rw [table_support, ActionBlock.graph_iff]
  exact chain_iff (d.1 i) (e.1 (f i)) (d.1 j) (e.1 (f j)) g.support z hv hx hw

/-- A composite axis bit uses the same finite trace as support. -/
theorem axis_comp_graph {x : U.Axis i} {v : V.Axis (f i)} {y : W.Axis ((b ∘ f) i)}
    {w : V.Axis (f j)} (z : W.Axis ((b ∘ f) j))
    (hv : (e.2.1 (f i)).val.2.graph () y v) (hx : (d.2.1 i).val.2.graph () v x)
    (hw : (d.2.1 j).val.1.graph () (g.axis x) w) :
    ((t i j g).val.2.1 ((b ∘ f) i) ((b ∘ f) j)).value (y, z) ↔
      (e.2.1 (f j)).val.1.graph () w z := by
  rw [table_axis, ActionBlock.graph_iff]
  exact chain_iff (d.2.1 i) (e.2.1 (f i)) (d.2.1 j) (e.2.1 (f j)) g.axis z hv hx hw

/-- A composite observable bit uses inverse slots at the second context
and forward slots at the first. -/
theorem observable_comp_graph {x : U.Observable j} {v : V.Observable (f j)}
    {y : W.Observable ((b ∘ f) j)} {w : V.Observable (f i)} (z : W.Observable ((b ∘ f) i))
    (hv : (e.2.2 (f j)).val.2.graph () y v) (hx : (d.2.2 j).val.2.graph () v x)
    (hw : (d.2.2 i).val.1.graph () (g.observable x) w) :
    ((t i j g).val.2.2 ((b ∘ f) j) ((b ∘ f) i)).value (y, z) ↔
      (e.2.2 (f i)).val.1.graph () w z := by
  rw [table_observable, ActionBlock.graph_iff]
  exact chain_iff (d.2.2 j) (e.2.2 (f j)) (d.2.2 i) (e.2.2 (f i)) g.observable z hv hx hw

end SHIGURE.Reconstruction.Geometry.RealMap
