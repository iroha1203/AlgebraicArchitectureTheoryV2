import Formal.SHIGURE.Part7.LocalReconstruction.GeometryLawMaps

/-! # Optional choices for functional invariant identifications (Example 22.2b)

## Implementation notes

The principal comparison contains only the index map. In the auxiliary
presentation one may also list both graphs of each value identification.
The existence test on the principal comparison is equivalent to existence
of a complete system of such local graphs. Different systems are allowed
and compose before passage to the choice-forgetting quotient.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry.LawMap

variable {L M N : LawTypes.{u}} {A B C : Type u}

/-- A choice of all invariant witnesses with their pointwise commutation equations. -/
structure Witness (f : LawMap L M) (a : A → B) (q : Quantities A L) (r : Quantities B M) where
  /-- A single identification for each quantity. -/
  identify : ∀ i, L.Value i ≃ M.Value (f.quantity i)
  /-- That one identification works for every object. -/
  value : ∀ i x, identify i (q.value i x) = r.value (f.quantity i) (a x)

namespace Witness

variable {f : LawMap L M} {g : LawMap M N} {a : A → B} {b : B → C}
    {q : Quantities A L} {r : Quantities B M} {s : Quantities C N}

/-- The local presentation of a witness consists of checked pairs of graphs. -/
def rows (f : LawMap L M) (a : A → B) (q : Quantities A L) (r : Quantities B M) :
    Rows (Witness f a q r) :=
  ((Rows.family fun i => Rows.bijection (L.Value i) (M.Value (f.quantity i))).check
    fun e => ∀ i x, e i (q.value i x) = r.value (f.quantity i) (a x)).pack
    { toFun := fun w => ⟨w.val, w.property⟩
      invFun := fun w => ⟨w.identify, w.value⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Any preserving principal map has at least one presentation, independently of the choice. -/
theorem exists_iff :
    Nonempty (rows f a q r).Data ↔
      ∀ i, ∃ w : L.Value i ≃ M.Value (f.quantity i),
        ∀ x, w (q.value i x) = r.value (f.quantity i) (a x) := by
  constructor
  · rintro ⟨t⟩ i
    let w := (rows f a q r).assemble t
    exact ⟨w.identify i, w.value i⟩
  · intro h
    choose e he using h
    exact ⟨(rows f a q r).assemble.symm ⟨e, he⟩⟩

/-- The existence clause provides an auxiliary presentation whenever one is wanted. -/
theorem exists_of_preserves {e : Equations L} {d : Equations M}
    (h : f.Preserves a e q d r) : Nonempty (Witness f a q r) :=
  (exists_iff.mpr h.quantity).map (rows f a q r).assemble

/-- Identity auxiliary presentation. -/
def identity (q : Quantities A L) : Witness (LawMap.identity L) id q q :=
  ⟨fun _ => Equiv.refl _, fun _ _ => rfl⟩

/-- Composition retains both directions of all the auxiliary choices. -/
def comp (h : Witness f a q r) (k : Witness g b r s) :
    Witness (f.comp g) (b ∘ a) q s where
  identify i := (h.identify i).trans (k.identify _)
  value i x := (congrArg (k.identify _) (h.value i x)).trans (k.value _ _)

/-- Two distinct identifications can agree on every observed value, even for a nonempty
object type. Thus uniqueness cannot replace the existence condition. -/
theorem choices_differ :
    ∃ f g : Option Bool ≃ Option Bool, f ≠ g ∧
      ∀ _ : Unit, f none = none ∧ g none = none := by
  refine ⟨Equiv.refl _, Equiv.swap (some false) (some true), ?_, fun _ => ⟨rfl, ?_⟩⟩
  · intro h
    have e := DFunLike.congr_fun h (some false)
    simp at e
  · exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

/-- On the same two observed values a proposed collapse cannot arise from a bijection. -/
theorem collapse_impossible :
    ¬ ∃ w : Option Bool ≃ Option Bool, ∀ b, w (some b) = none := by
  rintro ⟨w, hw⟩
  exact Bool.false_ne_true (Option.some.inj (w.injective ((hw false).trans (hw true).symm)))

end Witness

end SHIGURE.Reconstruction.Geometry.LawMap
