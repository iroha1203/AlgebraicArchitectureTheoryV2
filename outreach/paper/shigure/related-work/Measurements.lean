import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Repair classes (§4.2), linear observations and the dimension identity (§§4.6–4.7)

Use coordinates n in the translation space N of the affine family. For a chosen
origin ξ₀ the right hand side is b + F n and the reading is O n after subtraction
of its known constant part. The origin need not be feasible.
-/
namespace ArchSigPaper.Measurements
open LinearMap Module
variable {K : Type*} [Field K]
variable {X Y W : Type*} [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]

section
variable (f : X →ₗ[K] Y) (g : Y →ₗ[K] W) (o : W)

/-- The right hand side o is the negative of the initial defect. -/
theorem repair_exists_iff :
    (∃ y, g y = o) ↔ (range g).mkQ o = 0 := by
  rw [← mem_ker, Submodule.ker_mkQ, mem_range]

/-- Translate the fibre by one solution, then take differences modulo re-identifications. -/
def repairClass (p y : {z // g z = o}) :
    ker g ⧸ (range f).submoduleOf (ker g) :=
  ((range f).submoduleOf (ker g)).mkQ
    ⟨y.val - p.val, mem_ker.mpr (by rw [map_sub, y.property, p.property, sub_self])⟩

theorem repairClass_surjective (p : {z // g z = o}) :
    Function.Surjective (repairClass f g o p) := by
  intro c
  obtain ⟨v, rfl⟩ := ((range f).submoduleOf (ker g)).mkQ_surjective c
  have hv : g v.val = 0 := mem_ker.mp v.property
  refine ⟨⟨v.val + p.val, by rw [map_add, hv, zero_add, p.property]⟩, ?_⟩
  apply congrArg ((range f).submoduleOf (ker g)).mkQ
  exact Subtype.ext (add_sub_cancel_right _ _)

theorem repairClass_eq_iff (p y z : {w // g w = o}) :
    repairClass f g o p y = repairClass f g o p z ↔ ∃ b, z.val + f b = y.val := by
  unfold repairClass
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change (y.val - p.val) - (z.val - p.val) ∈ range f ↔ _
  rw [sub_sub_sub_cancel_right, mem_range]
  exact exists_congr fun b => by rw [add_comm, eq_sub_iff_add_eq]

/-- The complex condition ensures that every re-identification preserves a solution. -/
theorem translate_repair (h : g.comp f = 0) (p : {z // g z = o}) (b : X) :
    g (p.val + f b) = o := by
  rw [map_add, p.property, ← comp_apply, h, zero_apply, add_zero]

/-- Fixing any set of candidate edges retains the entire stabilizer. -/
theorem stabilizer (A : Submodule K Y) (p : Y) (b : X) :
    (b ∈ A.comap f ∧ p + f b = p) ↔ b ∈ ker f := by
  rw [mem_ker, Submodule.mem_comap]
  constructor
  · exact fun h => add_left_cancel (h.2.trans (add_zero p).symm)
  · exact fun h => by rw [h, add_zero]; exact ⟨A.zero_mem, rfl⟩

end

section
variable {N Z : Type*} [AddCommGroup N] [Module K N] [AddCommGroup Z] [Module K Z]
variable (D : Y →ₗ[K] W) (b : W) (F : N →ₗ[K] W) (O : N →ₗ[K] Z)

/-- The feasibility answer is constant on a fibre of O. -/
def Decides : Prop :=
  ∀ x y, O x = O y → (b + F x ∈ range D ↔ b + F y ∈ range D)

/-- Return one actual correction on feasible fibres, and distinguish infeasible ones. -/
def Fixes : Prop :=
  Decides D b F O ∧ ∃ f : Z → Y, ∀ x, b + F x ∈ range D → D (f (O x)) = b + F x

theorem decides_iff (hp : ∃ p, b + F p ∈ range D) :
    Decides D b F O ↔ ker O ≤ ker ((range D).mkQ.comp F) := by
  constructor
  · rintro dec n hn
    obtain ⟨p, h⟩ := hp
    have hm := (dec p (p+n) (by rw [map_add, mem_ker.mp hn, add_zero])).mp h
    rw [map_add, ← add_assoc] at hm
    rw [ker_comp, Submodule.ker_mkQ, Submodule.mem_comap]
    simpa using (range D).sub_mem hm h
  · intro hk x y eq
    rw [ker_comp, Submodule.ker_mkQ] at hk
    have hd : F (x-y) ∈ range D := hk (mem_ker.mpr (by rw [map_sub, eq, sub_self]))
    rw [map_sub] at hd
    constructor
    · intro h
      have e : b + F x - (F x - F y) = b + F y := by abel
      exact e ▸ (range D).sub_mem h hd
    · intro h
      have e : b + F y + (F x - F y) = b + F x := by abel
      exact e ▸ (range D).add_mem h hd

theorem fixes_iff (hp : ∃ p, b + F p ∈ range D) :
    Fixes D b F O ↔ ker O ≤ ker F := by
  constructor
  · rintro ⟨dec, f, hf⟩ n hn
    obtain ⟨p, h⟩ := hp
    have eq : O (p+n) = O p := by rw [map_add, mem_ker.mp hn, add_zero]
    have he := hf (p+n) ((dec p (p+n) eq.symm).mp h)
    rw [eq, hf p h, map_add, ← add_assoc] at he
    exact mem_ker.mpr (add_left_cancel (show b + F p + F n = b + F p + 0 by
      rw [add_zero]; exact he.symm))
  · intro hk
    have same (x y : N) (h : O x = O y) : F x = F y := by
      have hm : x - y ∈ ker O := mem_ker.mpr (by rw [map_sub, h, sub_self])
      exact sub_eq_zero.mp ((map_sub F x y).symm.trans (mem_ker.mp (hk hm)))
    refine ⟨fun x y h => by rw [same x y h], ?_⟩
    have lift (z : Z) : ∃ a : Y, ∀ x, O x = z → b + F x ∈ range D → D a = b + F x := by
      by_cases h : ∃ x, O x = z ∧ b + F x ∈ range D
      · obtain ⟨x, hx, ha⟩ := h
        obtain ⟨a, ea⟩ := mem_range.mp ha
        exact ⟨a, fun y hy _ => by rw [ea, same x y (hx.trans hy.symm)]⟩
      · exact ⟨0, fun x hx ha => (h ⟨x, hx, ha⟩).elim⟩
    exact ⟨fun z => Classical.choose (lift z),
      fun x hx => Classical.choose_spec (lift (O x)) x rfl hx⟩

/-- The rank bound for a fixed linear observation, attained by reading the image. -/
theorem rank_bound [FiniteDimensional K N] [FiniteDimensional K Z] (T : N →ₗ[K] W)
    (hk : ker O ≤ ker T) :
    finrank K (range T) ≤ finrank K Z ∧ ker T.rangeRestrict = ker T := by
  have h₁ := O.finrank_range_add_finrank_ker
  have h₂ := T.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono hk
  have h₄ := (range O).finrank_le
  refine ⟨by omega, ?_⟩
  ext x
  rw [mem_ker, mem_ker]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

end

section
variable (f : X →ₗ[K] Y) (g : Y →ₗ[K] W) (A : Submodule K Y)
/-- Rank-nullity applied only to vectors in the allowed subspace. -/
private theorem rank_on (A : Submodule K Y) (g : Y →ₗ[K] W) [FiniteDimensional K A] :
    finrank K (A.map g) + finrank K ↥(A ⊓ ker g) = finrank K A := by
  have h := (g.domRestrict A).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype] at h
  exact h

variable [FiniteDimensional K X] [FiniteDimensional K Y]

private theorem quotient_dim {P Q : Submodule K Y} (h : P ≤ Q) :
    finrank K (Q ⧸ P.submoduleOf Q) + finrank K P = finrank K Q := by
  have he := (P.submoduleOf Q).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe h).finrank_eq] at he
  exact he

/-- H¹ on A is the quotient of A ∩ ker g by A ∩ im f.
The last summand is the rank of the observation in the quotient by g(A),
restricted to the family of all requirements reachable before the restriction. -/
theorem dimension_identity (h : g.comp f = 0) :
    finrank K (Y ⧸ A) =
      finrank K (X ⧸ A.comap f) +
      (finrank K (ker g ⧸ (range f).submoduleOf (ker g)) -
       finrank K (↥(A ⊓ ker g) ⧸ (A ⊓ range f).submoduleOf (A ⊓ ker g))) +
      finrank K (range ((A.map g).mkQ.domRestrict (range g))) := by
  have hle : range f ≤ ker g := range_le_ker_iff.mpr h
  have h0 := A.finrank_quotient_add_finrank
  have h1 := (A.comap f).finrank_quotient_add_finrank
  have h2 := f.finrank_range_add_finrank_ker
  have h3 := rank_on (A.comap f) f
  have hker : ker f ≤ A.comap f := by
    intro x hx
    rw [Submodule.mem_comap, mem_ker.mp hx]
    exact A.zero_mem
  rw [Submodule.map_comap_eq, inf_comm (range f) A, inf_eq_right.mpr hker] at h3
  have h4 := g.finrank_range_add_finrank_ker
  have h5 := rank_on A g
  have h6 := quotient_dim hle
  have h7 := quotient_dim (inf_le_inf_left A hle)
  have h8 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ ker g) (range f)
  rw [inf_assoc, inf_eq_right.mpr hle] at h8
  have h9 := Submodule.finrank_mono (show (A ⊓ ker g) ⊔ range f ≤ ker g from
    sup_le inf_le_right hle)
  have h10 := rank_on (range g) (A.map g).mkQ
  rw [Submodule.ker_mkQ, inf_eq_right.mpr (map_le_range : A.map g ≤ range g)] at h10
  rw [range_domRestrict]
  omega

end

#print axioms repair_exists_iff
#print axioms repairClass_surjective
#print axioms repairClass_eq_iff
#print axioms translate_repair
#print axioms stabilizer
#print axioms decides_iff
#print axioms fixes_iff
#print axioms rank_bound
#print axioms dimension_identity

end ArchSigPaper.Measurements
