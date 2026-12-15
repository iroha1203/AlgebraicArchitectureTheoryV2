import Formal.SHIGURE.Part4.HomologicalFoundations.CountableTower
import Mathlib.CategoryTheory.CofilteredSystem

/-!
# Countable towers as inverse systems (Appendix C.4)

Implementation notes. The shift difference in C.4 uses adjacent linear maps,
while Mathlib tests the Mittag–Leffler condition on all arrows of a functor to
types. We forget the module structure only for this comparison. Using a
`ModuleCat` diagram here would require a further forgetful functor to access
`Functor.IsMittagLeffler`. The equivalence with sections keeps the coordinates
of the kernel unchanged.
-/

noncomputable section

namespace SHIGURE.CountableTower

open CategoryTheory Opposite

universe u v
variable {R : Type u} [CommRing R] {M : ℕ → Type v}
  [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  (r : ∀ n, M (n + 1) →ₗ[R] M n)

/-- The underlying inverse system of C.4, with each arrow evaluated by the
composite of the given adjacent maps. -/
@[simps]
def towerFunctor : ℕᵒᵖ ⥤ Type v where
  obj i := M i.unop
  map {i j} f := fun x => transition r j.unop f.unop.le x
  map_id i := by
    funext x
    change transition r i.unop (le_refl _) x = x
    simp only [transition_self, LinearMap.id_apply]
  map_comp {i j k} f g := by
    funext x
    exact (DFunLike.congr_fun (transition_comp r g.unop.le f.unop.le) x).symm

/-- C.4 stabilization agrees with Mathlib's Mittag–Leffler condition. Factoring
a transition gives one inclusion, so only the reverse inclusion is needed. -/
theorem mittagLeffler_iff_isMittagLeffler :
    MittagLeffler r ↔ (towerFunctor r).IsMittagLeffler := by
  rw [(towerFunctor r).isMittagLeffler_iff_subset_range_comp]
  constructor
  · intro h j
    obtain ⟨m, hm, hs⟩ := h j.unop
    refine ⟨op m, (homOfLE hm).op, ?_⟩
    intro k g
    exact (hs k.unop g.unop.le).ge
  · intro h n
    obtain ⟨i, f, hs⟩ := h (op n)
    refine ⟨i.unop, f.unop.le, ?_⟩
    intro k g
    apply le_antisymm
    · rw [← transition_comp r f.unop.le g]
      exact LinearMap.range_comp_le_range _ _
    · exact hs (homOfLE g).op

/-- A family in the C.4 kernel is compatible along every composite. -/
theorem transition_limit_apply (x : Limit r) {n m : ℕ} (h : n ≤ m) :
    transition r n h (x.val m) = x.val n := by
  induction h with
  | refl => simp only [transition_self, LinearMap.id_apply]
  | @step m h ih =>
    rw [transition_succ r h, LinearMap.comp_apply, ← (mem_limit_iff r x.val).1 x.property m, ih]

/-- C.4 identifies the kernel of the shift difference with the sections of
the underlying inverse system, by reading the same family at opposite indices. -/
@[simps]
def limitEquivSections : Limit r ≃ (towerFunctor r).sections where
  toFun x := ⟨fun i => x.val i.unop, fun {_ _} f => transition_limit_apply r x f.unop.le⟩
  invFun s := ⟨fun n => s.val (op n), by
    apply (mem_limit_iff r _).2
    intro n
    have h := s.property (homOfLE (Nat.le_succ n)).op
    change transition r n (Nat.le_succ_of_le (le_refl n)) (s.val (op (n+1))) = s.val (op n) at h
    rw [transition_succ r (le_refl n), transition_self] at h
    exact h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SHIGURE.CountableTower
