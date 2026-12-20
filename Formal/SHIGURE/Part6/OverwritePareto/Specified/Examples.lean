import Formal.SHIGURE.Part6.OverwritePareto.Specified.Dual
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Finite
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Impossible
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Network
import Formal.SHIGURE.Part6.OverwritePareto.Network.Examples
import Mathlib.Algebra.Field.ZMod

/-! # Distinguishing the observations of specified physical operations

## Implementation notes

Use the two parallel translations of Example 21.29 over the integers.
The shift is read as an integer or through its parity. Both are
homomorphisms on exactly the same family, and both decision and
numerical validity refer to the same first designated edge. We also
test the converse of Proposition 21.30, the full dual over the two-element
field, and the all-impossible case on the independent faces. A commuting
square shows why selecting slopes changes the kernel test.
-/

namespace SHIGURE.Ariadne.Overwrite.Parallel

open Query Query.Decision
open scoped SHIGURE.Ariadne.Overwrite

/-- The reference assignment in (21.21) really satisfies the parallel
face before any additional observations are made. -/
theorem first_soluble {R : Type*} [CommRing R] :
    ∃ x : {v : R | v - 0 ∈ (⊤ : Submodule R R)}, ∃ a, (data R).Laws first a x.val :=
  ⟨⟨0, trivial⟩, 0, (first_iff R 0 0).mpr rfl⟩

/-- An exact reading suffices to determine a concrete integer overwrite. -/
theorem integer_selects :
    Selects (fun x : {v : ℤ | v - 0 ∈ (⊤ : AddSubgroup ℤ)} => x.val)
      (fun x => ((data ℤ).overwriteSystem first).Valid x.val) := by
  apply ((data ℤ).overwrite_integer_kernel first ⊤ 0 (AddMonoidHom.id ℤ)
    first_soluble).mpr
  intro n hn
  have eq : n = 0 := hn.2
  exact eq ▸ map_zero _

/-- The same instance refutes sufficiency of the residue reading. Its
kernel contains two, which survives in the actual input coefficient. -/
theorem parity_not_selects :
    ¬ Selects (fun x : {v : ℤ | v - 0 ∈ (⊤ : AddSubgroup ℤ)} => (x.val : ZMod 2))
      (fun x => ((data ℤ).overwriteSystem first).Valid x.val) := by
  intro h
  have ker := ((data ℤ).overwrite_integer_kernel first ⊤ 0
    (Int.castRingHom (ZMod 2)).toAddMonoidHom first_soluble).mp h
  have eq : (data ℤ).overwriteB first 2 = 0 :=
    ker (show (2 : ℤ) ∈ (⊤ : AddSubgroup ℤ) ⊓
      (Int.castRingHom (ZMod 2)).toAddMonoidHom.ker from
        ⟨trivial, by change ((2 : ℤ) : ZMod 2) = 0; decide⟩)
  exact (by decide : (2 : ℤ) ≠ 0) ((effective_first ℤ 2).symm.trans (congrFun eq ()))

/-- The same parity reading is sufficient for a Boolean decision
because every value of the input gives a soluble equation. -/
theorem parity_decides :
    Selects (fun x : {v : ℤ | v - 0 ∈ (⊤ : AddSubgroup ℤ)} => (x.val : ZMod 2))
      (fun x => ((data ℤ).overwriteSystem first).Decision x.val) := by
  refine ⟨fun _ => true, fun x => ?_⟩
  apply (((data ℤ).overwriteSystem first).decide_true x.val).mpr
  rw [(data ℤ).overwrite_solvable_iff first (align ℤ)]
  exact ⟨fun _ => x.val, (first_iff ℤ _ _).mpr rfl⟩

/-- The sufficient sets of the first designation form a proper
subfamily when all finite scalar menus of Proposition 21.30 are tested. -/
theorem sufficient_strict :
    let family := fun (K : Finset (Edge Unit)) (J : Type) (q : J → ℤ →ₗ[ℤ] ℤ) =>
      {S : Set J | Selects
        (observe (Correction.ask {v | v - 0 ∈ (⊤ : Submodule ℤ ℤ)} q) S)
        (fun x => ((data ℤ).overwriteSystem K).Valid x.val)}
    (∀ (J : Type) [Finite J] (q : J → ℤ →ₗ[ℤ] ℤ), family first J q ⊆ family both J q) ∧
      ¬ ∀ (J : Type) [Finite J] (q : J → ℤ →ₗ[ℤ] ℤ), family both J q ⊆ family first J q := by
  intro family
  have sol : ∃ x : {v : ℤ | v - 0 ∈ (⊤ : Submodule ℤ ℤ)}, ∃ a, (data ℤ).Laws both a x.val :=
    ⟨⟨0, trivial⟩, 0, common_both ℤ 0⟩
  constructor
  · apply ((data ℤ).overwrite_ker_iff_finite first both ⊤ 0 first_soluble sol).mp
    rw [effective_both, LinearMap.zero_comp, LinearMap.ker_zero]
    exact le_top
  · intro bad
    have h := ((data ℤ).overwrite_ker_iff_finite both first ⊤ 0 sol first_soluble).mpr bad
    rw [effective_both, LinearMap.zero_comp, LinearMap.ker_zero] at h
    have eq := h (show (⟨1, trivial⟩ : (⊤ : Submodule ℤ ℤ)) ∈
      (⊤ : Submodule ℤ (⊤ : Submodule ℤ ℤ)) from trivial)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply] at eq
    exact one_ne_zero ((effective_first ℤ 1).symm.trans (congrFun eq ()))

/-- Direct use of the unrestricted rank formula on the nonconstant
middle row of Example 21.29. More scalar questions cannot beat one. -/
theorem dual_one :
    adaptiveCount (Correction.ask {v | v - 0 ∈ (⊤ : Submodule (ZMod 2) (ZMod 2))}
      (fun q : Module.Dual (ZMod 2) (ZMod 2) => q))
      (fun x => ((data (ZMod 2)).overwriteSystem first).Valid x.val) = 1 := by
  have inj : Function.Injective ((data (ZMod 2)).overwriteB first) := by
    intro x y h
    exact (effective_first _ x).symm.trans ((congrFun h ()).trans (effective_first _ y))
  refine ((data (ZMod 2)).overwrite_dual_counts first ⊤ 0 first_soluble).2.trans ?_
  rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_top,
    LinearMap.finrank_range_of_inj inj, Module.finrank_self, Nat.cast_one]

/-- Appending the row setting the first written shift equal to the input
destroys the former common answer for both edges. Every observation must
now be injective, including over the integers. -/
theorem extra_row_iff {I : Type*} [AddCommGroup I] (O : ℤ →ₗ[ℤ] I) :
    Selects (fun x : {v : ℤ | v - 0 ∈ (⊤ : Submodule ℤ ℤ)} => O x.val)
      (fun x (z : Option (↥both → ℤ)) =>
        z.elim (¬ ∃ a, (data ℤ).Laws both a x.val ∧ a fb = x.val)
          (fun a => (data ℤ).Laws both a x.val ∧ a fb = x.val)) ↔
      Function.Injective O := by
  have test := (data ℤ).overwrite_constrained_kernel both ⊤ 0 O (LinearMap.proj fb) 0
    LinearMap.id ⟨⟨0, trivial⟩, 0, common_both ℤ 0, (zero_add _).symm⟩
  simp only [LinearMap.id_apply, LinearMap.proj_apply, zero_add, top_inf_eq] at test
  refine test.trans ?_
  rw [← LinearMap.ker_eq_bot]
  constructor
  · intro h
    exact bot_unique fun n hn =>
      congrArg Prod.snd (show ((data ℤ).overwriteB both n, n) = (0, (0 : ℤ)) from h hn)
  · intro h
    rw [h]
    exact bot_le

end SHIGURE.Ariadne.Overwrite.Parallel

namespace SHIGURE.Ariadne.Overwrite.Independent
open Query Query.Decision
open scoped SHIGURE.Ariadne.Overwrite

/-- Without a soluble point, (21.21) is unnecessary. Failure is correct
without reading anything although the second face sees the input. -/
theorem hidden_impossible :
    (∀ v z, ((data ℤ).overwriteSystem noneSet).Valid v z ↔ z = none) ∧
      adaptiveCost (fun (_ : Unit) (v : (Set.univ : Set ℤ)) => v.val)
        (fun v => ((data ℤ).overwriteSystem noneSet).Valid v.val) (fun _ => 1) = 0 ∧
      (data ℤ).overwriteB noneSet 1 ≠ 0 := by
  have bad (v : ℤ) : ¬ ∃ a, (data ℤ).Laws noneSet a v :=
    fun ⟨a, ha⟩ => zero_ne_one ((none_iff ℤ a v).mp ha).1
  refine ⟨fun v => (data ℤ).overwrite_valid_iff_none noneSet (align ℤ) v (bad v),
    ((data ℤ).overwrite_impossible_costs noneSet (align ℤ)
      (fun x : (Set.univ : Set ℤ) => bad x.val) (fun _ : Unit => Subtype.val)
      (fun _ => 1)).2.1, ?_⟩
  intro h
  have hg := congrFun h true
  change -(0 : ℤ) - ((0 + retained ℤ ℤ noneSet ((data ℤ).T 1) g) - 0) = 0 at hg
  rw [retained_out ℤ _ _ g (by decide)] at hg
  change -(0 : ℤ) - ((0 + (Pi.single g 1 : Edge Unit → ℤ) g) - 0) = 0 at hg
  rw [Pi.single_eq_same] at hg
  exact (by decide : ¬ (-(0 : ℤ) - ((0 + 1) - 0) = 0)) hg

end SHIGURE.Ariadne.Overwrite.Independent

namespace SHIGURE.Ariadne.Overwrite.Commutation
open Query Network
open scoped SHIGURE.Ariadne.Overwrite

/-- The two paths apply the named loops in opposite orders. -/
abbrev cells := diagram (fun _ : Unit => pathF.cons true) (fun _ => pathG.cons false)

/-- The first operation is translation by the original integer input.
The second is initially the identity, with slope and shift to be written. -/
def data : Primitives ℤ ℤ ℤ cells where
  M _ := LinearEquiv.refl ℤ ℤ
  t₀ := 0
  T := LinearMap.single ℤ (fun _ => ℤ) f
  c₀ := 0
  C := 0

/-- Direct substitution in the commuting square. The slope must fix
the unknown translation, independently of the chosen written shift. -/
theorem laws_iff (m : ℤ ≃ₗ[ℤ] ℤ) (a : ↥second → ℤ) (v : ℤ) :
    (data.chooseSlopes second (fun _ => m)).Laws second a v ↔ m v = v := by
  let G := data.chooseSlopes second (fun _ => m)
  have hf (x : ℤ) : G.overwrite second a v f x = x + v := by
    refine (data.chooseSlopes_out second (fun _ => m) a v f (by decide) x).trans ?_
    change x + (0 + (Pi.single f v : Edge Unit → ℤ) f) = x + v
    rw [Pi.single_eq_same, zero_add]
  have hg (x : ℤ) : G.overwrite second a v g x = m x + a gv :=
    data.chooseSlopes_mem second (fun _ => m) a v gv x
  change (∀ _ : Unit, ∀ x : ℤ,
    (0 + 0) + G.overwrite second a v g (G.overwrite second a v f x) =
      G.overwrite second a v f (G.overwrite second a v g x)) ↔ _
  constructor
  · intro h
    have eq := h () 0
    rw [hf, hg, hf, hg, zero_add, zero_add, zero_add, map_zero, zero_add] at eq
    exact add_right_cancel (eq.trans (add_comm _ _))
  · intro h _ x
    rw [hf, hg, hf, hg, zero_add, zero_add, map_add, h, add_right_comm]

/-- The identity slope permits a common assignment at every input,
whereas sign reversal cannot handle both zero and one. Both have a
solution at zero, hence the difference is truly in (21.21). -/
theorem slope_changes_kernel :
    let pos := data.chooseSlopes second (fun _ => LinearEquiv.refl ℤ ℤ)
    let neg := data.chooseSlopes second (fun _ => LinearEquiv.neg ℤ)
    pos.Laws second 0 0 ∧ neg.Laws second 0 0 ∧
      (pos.overwriteB second 1 = 0) ∧ (neg.overwriteB second 1 ≠ 0) := by
  intro pos neg
  have hp : pos.Laws second 0 0 := (laws_iff _ 0 0).mpr (map_zero _)
  have hn : neg.Laws second 0 0 := (laws_iff _ 0 0).mpr (map_zero _)
  refine ⟨hp, hn, ?_, ?_⟩
  · exact (pos.laws_add_iff second (pos.alignment_of_laws second 0 0 hp) 0 0 1 hp).mp
      ((laws_iff (LinearEquiv.refl ℤ ℤ) 0 _).mpr rfl)
  · intro h
    have eq := (neg.laws_add_iff second (neg.alignment_of_laws second 0 0 hn) 0 0 1 hn).mpr h
    have ne := (laws_iff (LinearEquiv.neg ℤ) 0 _).mp eq
    rw [zero_add, LinearEquiv.neg_apply] at ne
    exact (by decide : (-1 : ℤ) ≠ 1) ne

/-- Returning slopes as well as constants permits the empty observation
by choosing the identity. Fixing the negative slope beforehand makes
that same observation insufficient. -/
theorem selection_vs_fixed :
    let F := {v : ℤ | v - 0 ∈ (⊤ : Submodule ℤ ℤ)}
    let o := fun x : F => (0 : ℤ →ₗ[ℤ] ℤ) x.val
    let neg := data.chooseSlopes second (fun _ => LinearEquiv.neg ℤ)
    Selects o (fun x (z : Option ((↥second → ℤ ≃ₗ[ℤ] ℤ) × (↥second → ℤ))) =>
        z.elim (¬ ∃ M a, (data.chooseSlopes second M).Laws second a x.val)
          (fun p => (data.chooseSlopes second p.1).Laws second p.2 x.val)) ∧
      ¬ Selects o (fun x => (neg.overwriteSystem second).Valid x.val) := by
  intro F o neg
  constructor
  · apply (data.overwrite_selects_slopes_iff second ⊤ 0 (0 : ℤ →ₗ[ℤ] ℤ)).mpr
    intro x
    let M := fun _ : ↥second => LinearEquiv.refl ℤ ℤ
    let pos := data.chooseSlopes second M
    have good (y : F) : pos.Laws second 0 y.val := (laws_iff (LinearEquiv.refl ℤ ℤ) 0 _).mpr rfl
    have ker := ((pos.overwrite_fiber_iff second ⊤ 0 (0 : ℤ →ₗ[ℤ] ℤ) x 0).mp
      (fun y _ => good y)).2
    have eq := (data.chooseSlopes_iff second M 0 x.val).mp (good x)
    exact .inr ⟨M, 0, eq.1, eq.2, ker⟩
  · intro h
    have ker := (data.overwrite_chosen_kernel second ⊤ 0 (0 : ℤ →ₗ[ℤ] ℤ)
      (fun _ => LinearEquiv.neg ℤ) ⟨⟨0, trivial⟩, 0, slope_changes_kernel.2.1⟩).2.mp h
    exact slope_changes_kernel.2.2.2 (ker ⟨trivial, rfl⟩)

end SHIGURE.Ariadne.Overwrite.Commutation
