import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization

/-! # Existence without a common answer

Example 20.6 uses two inputs with exactly one completion apiece. We keep
the constant reading as a component when the extra query is added.
-/

namespace SHIGURE.Query

/-- Example 20.6. A constant reading determines feasibility but no
candidate works simultaneously on its nonempty fiber. -/
theorem constant_feasibility :
    (∀ u : Bool, ∃ c : Bool, u = c) ∧
    Sufficient (fun _ : Bool => ()) (fun u => ∃ c : Bool, u = c) ∧
    common (fun _ : Bool => ()) (C := fun _ => Bool) (fun _ => Eq) () = ∅ ∧
    ¬ Selects (fun _ : Bool => ()) Eq := by
  have separation (c : Bool) (h : ∀ u : Bool, () = () → u = c) : False :=
    Bool.false_ne_true ((h false rfl).trans (h true rfl).symm)
  refine ⟨fun u => ⟨u, rfl⟩, fun x y _ => propext ⟨fun _ => ⟨y, rfl⟩,
    fun _ => ⟨x, rfl⟩⟩, Set.eq_empty_iff_forall_notMem.mpr separation, ?_⟩
  intro h
  obtain ⟨c, hc⟩ := (selects_iff _ _).mp h (Set.rangeFactorization _ true)
  exact separation c hc

/-- The constant observation does not determine the input as an output. -/
theorem constant_not_sufficient : ¬ Sufficient (fun _ : Bool => ()) id :=
  fun h => Bool.false_ne_true (h (x := false) (y := true) rfl)

/-- The identity query in Example 20.6 gives exactly a singleton set of
valid candidates at either feasible reading. -/
theorem identity_recovers :
    (∀ b : Bool, common (fun u => ((), u)) (C := fun _ => Bool)
      (fun _ => Eq) ((), b) = {b}) ∧ Selects (fun u : Bool => ((), u)) Eq := by
  refine ⟨fun b => Set.ext fun c => ?_, fun b => b.val.2, fun _ => rfl⟩
  exact ⟨fun h => (h b rfl).symm, fun h x e => (congrArg Prod.snd e).trans (Eq.symm h)⟩

/-- Theorem 20.4 still applies if both the inputs and the output type
are empty. Asking for a function on all of Unit would lose this case. -/
theorem empty_factor :
    (∃! g : Set.range (fun _ : Empty => ()) → Empty,
      id = g ∘ Set.rangeFactorization (fun _ : Empty => ())) ∧ ¬ Nonempty (Unit → Empty) :=
  ⟨(factor_iff _ _).mpr (fun x => nomatch x), fun ⟨g⟩ => nomatch g ()⟩

end SHIGURE.Query
