import Formal.SHIGURE.Part7.FiniteDetermination.LensDetermination
import Mathlib.Data.Fintype.Inv

/-! # Computing a lens change from a complete finite fiber

## Implementation notes

This gives the finite product version of the lens consequence of Theorem 23.1.
The input lists candidate outputs, including noninjective functions.
The visible permutation may move the reference view. Only the hidden
carrier needs enumeration, and the inverse is found by finite search.
-/

universe u

namespace SHIGURE.FiniteDetermination.LensChange.ProductReading

variable {V K : Type u}

/-- The second coordinate identifies the actual reference fiber with the internal type. -/
def fiber (v₀ : V) : (Lens.product V K).Complement v₀ ≃ K where
  toFun c := c.val.2
  invFun x := ⟨(v₀, x), rfl⟩
  left_inv c := Subtype.ext (Prod.ext c.property.symm rfl)
  right_inv _ := rfl

/-- Record the internal permutation for a fixed visible action. -/
def permutation (v₀ : V) (σ : Equiv.Perm V) :
    Over (Lens.product V K) σ ≃ Equiv.Perm K :=
  (rowEquiv (L := Lens.product V K) v₀ σ).trans (fiber (K := K) v₀).permCongr

/-- This permutation is directly observable at every input of the reference fiber. -/
theorem permutation_apply (v₀ : V) (σ : Equiv.Perm V) (f : Over (Lens.product V K) σ) (x : K) :
    permutation v₀ σ f x = (f.val.hom.state (v₀, x)).2 := rfl

/-- The recovered pair acts pointwise, even if the chosen view itself moves. -/
theorem state (v₀ : V) (σ : Equiv.Perm V) (f : Over (Lens.product V K) σ) (v : V) (x : K) :
    f.val.hom.state (v, x) = (σ v, permutation v₀ σ f x) := by
  have h := state_formula (L := Lens.product V K) v₀ f v ((fiber v₀).symm x)
  have view := congrArg Prod.fst h
  have hidden := congrArg (fun y => (fiber (K := K) v₀) y.2) h
  exact Prod.ext view hidden

variable [Fintype K]

/-- Read all points of the finite set in the original model, before testing a table. -/
def read (v₀ : V) {σ : Equiv.Perm V} (f : Over (Lens.product V K) σ)
    (x : ↥(Finset.univ : Finset K)) : K :=
  (f.val.hom.state (v₀, x.val)).2

/-- The raw table covers exactly the listed elements of K. -/
def values (t : ↥(Finset.univ : Finset K) → K) (x : K) : K := t ⟨x, Finset.mem_univ _⟩

/-- Test only bijectivity of the given row. -/
def Coherent (t : ↥(Finset.univ : Finset K) → K) : Prop := Function.Bijective (values t)

/-- A swap is a legal reading, while two copies of the same output are not. -/
theorem two_points :
    Coherent (K := Bool) (fun x => !x.val) ∧
    ¬ Coherent (K := Bool) (fun _ => false) := by
  constructor
  · exact Function.Involutive.bijective Bool.not_not
  · exact fun h => Bool.false_ne_true (h.1 rfl)

/-- A change reads as a coherent row on the displayed finite support. -/
def full (v₀ : V) (σ : Equiv.Perm V) :
    Over (Lens.product V K) σ → {t : ↥(Finset.univ : Finset K) → K // Coherent t} :=
  fun f => ⟨read v₀ f, (permutation v₀ σ f).bijective⟩

/-- Every such raw row determines a unique change, including when the hidden carrier is empty. -/
theorem determining (v₀ : V) (σ : Equiv.Perm V) :
    Determining (full (K := K) v₀ σ) := by
  constructor
  · intro f g e
    apply (permutation v₀ σ).injective
    exact Equiv.ext fun x => congrArg (fun t => t.val ⟨x, Finset.mem_univ _⟩) e
  · intro t
    let p := Equiv.ofBijective (values t.val) t.property
    refine ⟨(permutation v₀ σ).symm p, Subtype.ext (funext fun x => ?_)⟩
    exact Equiv.congr_fun ((permutation v₀ σ).apply_symm_apply p) x.val

variable [DecidableEq K]

/-- The two finite quantifier checks on the raw row suffice for a decision. -/
instance decideCoherent (t : ↥(Finset.univ : Finset K) → K) : Decidable (Coherent t) := by
  unfold Coherent Function.Bijective Function.Injective Function.Surjective
  infer_instance

/-- Compute the inverse from the table itself. -/
def recover? (v₀ : V) (σ : Equiv.Perm V) (t : ↥(Finset.univ : Finset K) → K) :
    Option (Over (Lens.product V K) σ) :=
  if h : Coherent t then
    some ((permutation v₀ σ).symm
      ⟨values t, Fintype.bijInv h, Fintype.leftInverse_bijInv h, Fintype.rightInverse_bijInv h⟩)
  else none

/-- Rejection occurs exactly for the tables that fail the local test. -/
theorem recover_none_iff (v₀ : V) (σ : Equiv.Perm V) (t : ↥(Finset.univ : Finset K) → K) :
    recover? v₀ σ t = none ↔ ¬ Coherent t := by
  unfold recover?
  split <;> simp_all

/-- Each returned change has the requested row, and every original change is recovered. -/
theorem recover_some_iff (v₀ : V) (σ : Equiv.Perm V) (t : ↥(Finset.univ : Finset K) → K)
    (f : Over (Lens.product V K) σ) : recover? v₀ σ t = some f ↔ read v₀ f = t := by
  unfold recover?
  split
  · rw [Option.some.injEq, Equiv.symm_apply_eq]
    constructor
    · intro e
      exact funext fun x => Equiv.congr_fun e.symm x.val
    · intro e
      exact Equiv.ext fun x => congrFun e.symm ⟨x, Finset.mem_univ _⟩
  · rename_i h
    exact iff_of_false (by intro e; cases e) (fun e => h (e ▸ (full v₀ σ f).property))

section Tests

open Lens.BooleanExample

/-- A finite recovery actually returns the complement flip. It rejects
a constant second coordinate on precisely the same product lens. -/
theorem recovered_flip :
    recover? false (Equiv.refl Bool) (K := Bool) (fun x => !x.val) = some flip ∧
    recover? false (Equiv.refl Bool) (K := Bool) (fun _ => false) = none :=
  ⟨(recover_some_iff _ _ _ _).mpr rfl, (recover_none_iff _ _ _).mpr two_points.2⟩

/-- Permuting the complement only over the other view gives an invertible state map. -/
def conditional : Equiv.Perm lens.State :=
  Equiv.prodCongrRight fun v : Bool => if v then Equiv.swap false true else Equiv.refl Bool

/-- A permutation can fix a whole fiber pointwise and still fail the update square.
The comparison with the actual lens automorphism uses the same coordinate test. -/
theorem updates_required :
    (∀ x, lens.get (conditional x) = lens.get x) ∧
    (∀ x : lens.Complement false, conditional x.val = x.val) ∧
    ¬ (∀ a w, conditional (lens.put a w) = lens.put (conditional a) w) ∧
    (∀ (v w : Bool) (c : lens.Complement false),
      (lens.coordinates false (flip.val.hom.state (lens.put c.val v))).2 =
      (lens.coordinates false (flip.val.hom.state (lens.put c.val w))).2) := by
  refine ⟨fun _ => rfl, ?_, ?_, (put_iff_independent (L := lens) false flip.val.hom.state
    (fun _ => rfl)).mp flip.val.hom.put_comm⟩
  · rintro ⟨⟨v, c⟩, hv⟩
    change v = false at hv
    subst v
    rfl
  · rw [put_iff_independent (L := lens) false conditional (fun _ => rfl)]
    intro h
    have e := h false true ⟨(false, false), rfl⟩
    exact Bool.false_ne_true (congrArg (fun c => c.val.2) e)

end Tests

end SHIGURE.FiniteDetermination.LensChange.ProductReading
