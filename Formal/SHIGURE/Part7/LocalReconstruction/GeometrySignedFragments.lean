import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedQueries

/-! # Finite tests for a signed graph fragment (Example 22.2b)

## Implementation notes

Trace points at a given comparison. If an actual-action query starts in
an inactive fiber, it suffices to fix the image of the context. Otherwise
the specified inverse finds a unique preimage. Fix its image and that of
its value under the triple. These two tests also cover a false answer
caused by a wrong final name or value. In particular there is no finite
enumeration hypothesis on the fibers, their function spaces or the names.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry.SignedQuery

open CategoryTheory

variable {L : Type u} {m : Mode} {glue diagrams : Bool}
  {X Y : SignedRecord.{u,v} m glue diagrams L}

/-- The finite family of answers with its query names retained. -/
def fragment (f : X ⟶ Y) (S : Finset (SignedQuery X.record.basic.names Y.record.basic.names m)) :
    ↥S → Prop :=
  fun x => answer f x.val

/-- A comparison of fragments tests just the named answers. -/
theorem fragment_eq_iff (f g : X ⟶ Y) (S : Finset (SignedQuery X.record.basic.names
    Y.record.basic.names m)) :
    fragment f S = fragment g S ↔ ∀ q ∈ S, (answer f q ↔ answer g q) :=
  ⟨fun h q hq => iff_of_eq (congrFun h ⟨q, hq⟩),
    fun h => funext fun q => propext (h q.val q.property)⟩

/-- A single actual-action query needs at most two forward points. The
generic input and output tags permit observables to travel in reverse order. -/
private theorem action_support (a : X ⟶ Y) (i : X.record.basic.names.Ctx)
    {A : Type u} (src dst : A → Forward X.record.basic.names)
    {V : Y.record.basic.names.Ctx → Type u} (tag : ∀ k, V k → Forward Y.record.basic.names)
    (hn : ∀ i j x y, tag i x = tag j y → i = j)
    (ht : ∀ i, Function.Injective (tag i))
    (e : ∀ b : X ⟶ Y, A ≃ V (b.val.context.arrows.obj i))
    (he : ∀ (b : X ⟶ Y) x, b.val.forward (src x) = tag _ (e b x))
    (k : Y.record.basic.names.Ctx) (y : V k) (z : Forward Y.record.basic.names) :
    ∃ S : Finset (Forward X.record.basic.names), ∀ b : X ⟶ Y,
      (∀ p ∈ S, a.val.forward p = b.val.forward p) →
      ((∃ x, a.val.forward (src x) = tag k y ∧ a.val.forward (dst x) = z) ↔
       (∃ x, b.val.forward (src x) = tag k y ∧ b.val.forward (dst x) = z)) := by
  classical
  by_cases h : a.val.context.arrows.obj i = k
  · subst k
    obtain ⟨x, rfl⟩ := (e a).surjective y
    have at_x (b : X ⟶ Y) (p : b.val.forward (src x) = tag _ (e a x)) :
        (∃ t, b.val.forward (src t) = tag _ (e a x) ∧ b.val.forward (dst t) = z) ↔
          b.val.forward (dst x) = z := by
      refine ⟨?_, fun r => ⟨x, p, r⟩⟩
      rintro ⟨t, pt, r⟩
      have eq := (he b t).symm.trans (pt.trans (p.symm.trans (he b x)))
      have : t = x := (e b).injective (ht _ eq)
      exact this ▸ r
    refine ⟨{src x, dst x}, fun b hb => ?_⟩
    rw [at_x a (he a x), at_x b ((hb (src x) (by simp)).symm.trans (he a x)),
      hb (dst x) (by simp)]
  · refine ⟨{.context i}, fun b hb => iff_of_false ?_ ?_⟩
    · rintro ⟨x, hx, _⟩
      exact h (hn _ _ _ _ ((he a x).symm.trans hx))
    · rintro ⟨x, hx, _⟩
      exact h ((Forward.context.inj (hb (.context i) (by simp))).trans
        (hn _ _ _ _ ((he b x).symm.trans hx)))

/-- Give separate tests on the two graphs. Each query uses one variance, so
agreement on the other side is immaterial. -/
theorem point_support (a : X ⟶ Y)
    (q : SignedQuery X.record.basic.names Y.record.basic.names m) :
    ∃ (S : Finset (Forward X.record.basic.names)) (T : Finset (Reverse Y.record.basic.names)),
    ∀ b : X ⟶ Y, (∀ p ∈ S, a.val.forward p = b.val.forward p) →
      (∀ p ∈ T, a.val.reverse p = b.val.reverse p) → (answer a q ↔ answer b q) := by
  classical
  cases q with
  | forward x y =>
    refine ⟨{x}, ∅, fun b h _ => ?_⟩
    rw [forward_iff, forward_iff, h x (by simp)]
  | reverse y x =>
    refine ⟨∅, {y}, fun b _ h => ?_⟩
    rw [reverse_iff, reverse_iff, h y (by simp)]
  | support i j g k l y z =>
    obtain ⟨S, h⟩ := action_support a i (Forward.support i)
      (fun x => .support j (g.support x)) Forward.support
      (fun _ _ _ _ e => (Forward.support.inj e).1)
      (fun _ _ _ e => eq_of_heq (Forward.support.inj e).2)
      (fun b => b.val.realization.support i) (fun _ _ => rfl) k y (.support l z)
    exact ⟨S, ∅, fun b hb _ => h b hb⟩
  | axis i j g k l y z =>
    obtain ⟨S, h⟩ := action_support a i (Forward.axis i)
      (fun x => .axis j (g.axis x)) Forward.axis
      (fun _ _ _ _ e => (Forward.axis.inj e).1)
      (fun _ _ _ e => eq_of_heq (Forward.axis.inj e).2)
      (fun b => b.val.realization.axis i) (fun _ _ => rfl) k y (.axis l z)
    exact ⟨S, ∅, fun b hb _ => h b hb⟩
  | observable i j g k l y z =>
    obtain ⟨S, h⟩ := action_support a j (Forward.realized j)
      (fun x => .realized i (g.observable x)) Forward.realized
      (fun _ _ _ _ e => (Forward.realized.inj e).1)
      (fun _ _ _ e => eq_of_heq (Forward.realized.inj e).2)
      (fun b => b.val.realization.observable j) (fun _ _ => rfl) k y (.realized l z)
    exact ⟨S, ∅, fun b hb _ => h b hb⟩

/-- Combine the point tests for a whole finite fragment. An unused variance
is witnessed by the empty set of points. -/
theorem fragment_points (a : X ⟶ Y)
    (S : Finset (SignedQuery X.record.basic.names Y.record.basic.names m)) :
    ∃ (D : Finset (Forward X.record.basic.names)) (E : Finset (Reverse Y.record.basic.names)),
    ∀ b : X ⟶ Y, (∀ p ∈ D, a.val.forward p = b.val.forward p) →
      (∀ p ∈ E, a.val.reverse p = b.val.reverse p) → fragment a S = fragment b S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, ∅, fun b _ _ => (fragment_eq_iff a b _).mpr fun q h =>
      False.elim (Finset.notMem_empty q h)⟩
  | @insert q S _ ih =>
    obtain ⟨D, E, ih⟩ := ih
    obtain ⟨D', E', hq⟩ := point_support a q
    refine ⟨D' ∪ D, E' ∪ E, fun b hd he => (fragment_eq_iff a b _).mpr ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact hq b (fun x hx => hd x (Finset.mem_union.mpr (.inl hx)))
        (fun x hx => he x (Finset.mem_union.mpr (.inl hx)))
    · exact (fragment_eq_iff a b _).mp (ih b
        (fun x hx => hd x (Finset.mem_union.mpr (.inr hx)))
        (fun x hx => he x (Finset.mem_union.mpr (.inr hx)))) p h

variable {Z : SignedRecord.{u,v} m glue diagrams L}

/-- Arbitrary other input comparisons with the same two finite fragments
have the same requested output fragment. Both input fragments use only
positive graph pairs, even when the output fragment includes negative bits. -/
theorem finite_support (f : X ⟶ Y) (g : Y ⟶ Z)
    (S : Finset (SignedQuery X.record.basic.names Z.record.basic.names m)) :
    ∃ (D : Finset (SignedQuery X.record.basic.names Y.record.basic.names m))
      (E : Finset (SignedQuery Y.record.basic.names Z.record.basic.names m)),
    ∀ (f' : X ⟶ Y) (g' : Y ⟶ Z),
      fragment f D = fragment f' D → fragment g E = fragment g' E →
        fragment (f ≫ g) S = fragment (f' ≫ g') S := by
  classical
  obtain ⟨U, V, fix⟩ := fragment_points (f ≫ g) S
  let x₁ := fun x => forward (m := m) x (f.val.forward x)
  let x₂ := fun x => forward (m := m) (f.val.forward x) (g.val.forward (f.val.forward x))
  let z₂ := fun z => reverse (m := m) z (g.val.reverse z)
  let z₁ := fun z => reverse (m := m) (g.val.reverse z) (f.val.reverse (g.val.reverse z))
  refine ⟨U.image x₁ ∪ V.image z₁, U.image x₂ ∪ V.image z₂, ?_⟩
  intro f' g' hf hg
  have ha := (fragment_eq_iff f f' _).mp hf
  have hb := (fragment_eq_iff g g' _).mp hg
  apply fix
  · intro x hx
    have h₁ : f'.val.forward x = f.val.forward x :=
      (ha (x₁ x) (Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ hx)))).mp
        ((forward_iff _ _ _).mpr rfl)
    have h₂ : g'.val.forward (f.val.forward x) = g.val.forward (f.val.forward x) :=
      (hb (x₂ x) (Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ hx)))).mp
        ((forward_iff _ _ _).mpr rfl)
    exact (f.val.forward_comp g.val x).trans
      (((f'.val.forward_comp g'.val x).trans ((congrArg g'.val.forward h₁).trans h₂)).symm)
  · intro z hz
    have h₂ : g'.val.reverse z = g.val.reverse z :=
      (hb (z₂ z) (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hz)))).mp
        ((reverse_iff _ _ _).mpr rfl)
    have h₁ : f'.val.reverse (g.val.reverse z) = f.val.reverse (g.val.reverse z) :=
      (ha (z₁ z) (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hz)))).mp
        ((reverse_iff _ _ _).mpr rfl)
    exact (f.val.reverse_comp g.val z).trans
      (((f'.val.reverse_comp g'.val z).trans ((congrArg f'.val.reverse h₂).trans h₁)).symm)

end SHIGURE.Reconstruction.Geometry.SignedQuery
