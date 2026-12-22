import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRows

/-! # Formation over an entire Atom configuration (Example 22.2b)

## Implementation notes

Configurations on the same family can have different relation and
identification predicates. Object formation takes all three predicates.
The carrier of object names is independent. An object records its
configuration, a structure value and a quantity value. Each of these
is read separately, before the equation on the output of formation.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

/-- A selected value, with its own independently declared type. -/
structure Selection where
  /-- The value type. -/
  Carrier : Type u
  /-- The selected entry. -/
  value : Carrier

/-- Query the carrier first and the selected value in that carrier second. -/
def Selection.rows : Rows Selection.{u} :=
  ((Rows.point (Type u)).next (V := fun T => T) Rows.point).pack
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => ⟨p.Carrier, p.value⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- An arbitrary input to object formation. The configurations produced
by finite composition will satisfy additional support equations. -/
@[ext]
structure Configuration (A : Type u) where
  /-- Family membership. -/
  member : A → Prop
  /-- Binary composition data. -/
  related : A → A → Prop
  /-- Binary identification data, independent of composition. -/
  identified : A → A → Prop

namespace Configuration

variable {A B D : Type u}

/-- Independently query membership and every pair of both relations. -/
def rows (A : Type u) : Rows (Configuration A) :=
  let p := Rows.entries fun _ : A => Prop
  let r := Rows.family fun _ : A => p
  (p.pair (r.pair r)).pack
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      invFun := fun c => (c.member, c.related, c.identified)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A directed Atom action must pass all three tests on its actual endpoints. -/
structure Preserves (c : Configuration A) (d : Configuration B) (f : A → B) : Prop where
  /-- Family preservation. -/
  member : ∀ a, c.member a → d.member (f a)
  /-- Relation preservation. -/
  related : ∀ a b, c.related a b → d.related (f a) (f b)
  /-- Identification preservation. -/
  identified : ∀ a b, c.identified a b → d.identified (f a) (f b)

/-- Identity action on any configuration. -/
theorem preserves_id (c : Configuration A) : c.Preserves c id :=
  ⟨fun _ => id, fun _ _ => id, fun _ _ => id⟩

/-- Forward preservation suffices for composable operations. -/
theorem Preserves.comp {c : Configuration A} {d : Configuration B} {p : Configuration D}
    {f : A → B} {g : B → D} (h : c.Preserves d f) (k : d.Preserves p g) :
    c.Preserves p (g ∘ f) :=
  ⟨fun _ x => k.member _ (h.member _ x), fun _ _ x => k.related _ _ (h.related _ _ x),
    fun _ _ x => k.identified _ _ (h.identified _ _ x)⟩

/-- Transport the whole configuration by a specified Atom bijection. -/
def transport (c : Configuration A) (e : A ≃ B) : Configuration B :=
  ⟨fun x => c.member (e.symm x), fun x y => c.related (e.symm x) (e.symm y),
    fun x y => c.identified (e.symm x) (e.symm y)⟩

/-- Equality of transported configurations can be checked one primitive bit at a time. -/
theorem transport_eq_iff (c : Configuration A) (e : A ≃ B) (d : Configuration B) :
    c.transport e = d ↔
      (∀ x, c.member x ↔ d.member (e x)) ∧
      (∀ x y, c.related x y ↔ d.related (e x) (e y)) ∧
      (∀ x y, c.identified x y ↔ d.identified (e x) (e y)) := by
  constructor
  · rintro rfl
    simp [transport]
  · rintro ⟨hm, hr, hi⟩
    apply Configuration.ext
    · funext x
      exact propext (by simpa only [Equiv.apply_symm_apply] using hm (e.symm x))
    · funext x y
      exact propext (by simpa only [Equiv.apply_symm_apply] using hr (e.symm x) (e.symm y))
    · funext x y
      exact propext (by simpa only [Equiv.apply_symm_apply] using hi (e.symm x) (e.symm y))

/-- Identity transport fixes all primitive entries. -/
theorem transport_refl (c : Configuration A) : c.transport (Equiv.refl A) = c := rfl

/-- Composite transport uses the two inverse Atom graphs in reverse order. -/
theorem transport_trans (c : Configuration A) (e : A ≃ B) (g : B ≃ D) :
    c.transport (e.trans g) = (c.transport e).transport g := rfl

end Configuration

/-- Information at every object name and the rule selecting a name for
each complete configuration. Several names can have the same configuration. -/
structure Formation (A I : Type u) where
  /-- Configuration at every possible operation endpoint. -/
  config : I → Configuration A
  /-- Structure data, including the declared type. -/
  structures : I → Selection.{u}
  /-- Selected quantities, including the declared type. -/
  quantities : I → Selection.{u}
  /-- Object name formed from each configuration. -/
  form : Configuration A → I

/-- Reconstruct endpoint fields by primitive queries, and object formation
by the graph of the selected name on each configuration. -/
def Formation.rows (A I : Type u) : Rows (Formation A I) :=
  let cfg := Rows.family fun _ : I => Configuration.rows A
  let val := Rows.family fun _ : I => Selection.rows.{u}
  ((cfg.pair (val.pair val)).pair (Rows.graph (Configuration A) I)).pack
    { toFun := fun p => ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
      invFun := fun r => ((r.config, r.structures, r.quantities), r.form)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end SHIGURE.Reconstruction.Geometry
