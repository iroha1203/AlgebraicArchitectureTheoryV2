import Formal.SHIGURE.Part3.QuotientsSymmetry.AbelianKernelLifts
import Formal.SHIGURE.Part3.QuotientsSymmetry.HolonomyExamples
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.FinCases

/-! # Example 9.24. The actual cyclic projection and sign map -/
namespace SHIGURE.AbelianKernelLifts
noncomputable section
attribute [local instance] Graph.toQuiver

/-- Example 9.24 uses one vertex and one loop to test both extensions on the same graph. -/
def squareGraph : Graph where
  Vertex := Unit
  Edge := Unit
  src _ := ()
  dst _ := ()

/-- The Law of Example 9.24 compares two traversals with the empty path, reducing lift existence to
a square equation. -/
def squareLaws : Laws squareGraph where
  Rel := Unit
  src _ := ()
  dst _ := ()
  lhs _ := appendEdge squareGraph () (appendEdge squareGraph () .nil)
  rhs _ := .nil

/-- On the single named edge, the path law is the involution equation. -/
private theorem square_iff {M : Type*} [Monoid M] (a : squareGraph.Edge → M) :
    Satisfies squareLaws a ↔ a () * a () = 1 := by
  constructor
  · intro h
    simpa only [squareLaws, word_appendEdge, word_nil, mul_one] using h ()
  · intro h f
    simpa only [squareLaws, word_appendEdge, word_nil, mul_one] using h

/-- The two occurrences of the loop contribute an edge correction and its transport. -/
private theorem square_d1 {A E H : Type*} [AddCommGroup A] [Group E] [Group H]
    (S : GroupExtension (Multiplicative A) E H) (a : squareGraph.Edge → E)
    (b : squareGraph.Edge → A) (f : squareLaws.Rel) :
    d1 squareLaws S a b f = b () + act S (a ()) (b ()) := by
  rw [d1_apply squareLaws S a b f]
  simp [squareLaws, phi_appendEdge, phi_nil]

namespace CyclicFour
/-- The cyclic group of order four in multiplicative notation. -/
abbrev C4 := Multiplicative (ZMod 4)
/-- The cyclic group of order two in multiplicative notation. -/
abbrev C2 := Multiplicative (ZMod 2)
/-- Example 9.24 uses divisibility of four by two to define the visible projection in cyclic
coordinates. -/
def π : C4 →* C2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative

/-- In Example 9.24 the cyclic kernel generator maps to two modulo four, the defect of the chosen
lift. -/
def inclusion : C2 →* C4 where
  toFun x := .ofAdd (if x.toAdd = 0 then 0 else 2)
  map_one' := by decide
  map_mul' x y := by fin_cases x <;> fin_cases y <;> decide

/-- The explicit cyclic kernel parametrization is faithful. -/
theorem inclusion_injective : Function.Injective inclusion := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide
/-- The image of the explicit inclusion is exactly the full projection kernel. -/
theorem inclusion_exact : inclusion.range = π.ker := by
  ext x
  change (∃ k : C2, inclusion k = x) ↔ π x = 1
  fin_cases x <;> decide
/-- The residues zero and one supply the preimages required by the cyclic group extension in Example
9.24. -/
theorem projection_surjective : Function.Surjective π := by
  intro x
  fin_cases x
  · exact ⟨.ofAdd 0, by decide⟩
  · exact ⟨.ofAdd 1, by decide⟩

/-- The exact extension with the indicated original projection and cyclic kernel. -/
def extension : GroupExtension C2 C4 C2 :=
  ⟨inclusion, π, inclusion_injective, inclusion_exact, projection_surjective⟩

/-- Assign the nonidentity visible element to the named loop. -/
def visible : squareGraph.Edge → C2 := fun _ => .ofAdd 1

/-- The specified original group element above the nontrivial visible loop. -/
def reference : Reference extension visible := ⟨fun _ => .ofAdd 1, fun _ => by change π (.ofAdd 1) = .ofAdd 1; decide⟩

/-- In Example 9.24 the residue one modulo two satisfies the loop Law, so Theorem 9.23 applies to
the cyclic defect. -/
theorem lawful : Satisfies squareLaws visible := by
  intro f
  simp only [squareLaws, visible, word_appendEdge, word_nil, mul_one]
  decide

/-- Example 9.24(a). The nonzero defect survives the zero differential, preventing a square lift. -/
theorem cyclicFour_obstruction :
    delta squareLaws extension lawful reference () = 1 ∧
    inclusion (.ofAdd (delta squareLaws extension lawful reference ())) = .ofAdd 2 ∧
    (∀ k, act extension (reference.edge ()) k = k) ∧ d1 squareLaws extension reference.edge = 0 ∧
    IsEmpty (Lift squareLaws extension visible) := by
  have hd : delta squareLaws extension lawful reference () = 1 := by
    apply Multiplicative.ofAdd.injective
    apply inclusion_injective
    calc
      _ = _ := inl_delta squareLaws extension lawful reference ()
      _ = inclusion (.ofAdd 1) := by
        simp only [squareLaws, word_appendEdge, word_nil, mul_one, inv_one]
        decide
  have ha (k : ZMod 2) : act extension (reference.edge ()) k = k := by
    apply Multiplicative.ofAdd.injective
    apply inclusion_injective
    calc
      _ = _ := inl_act extension (reference.edge ()) k
      _ = inclusion (.ofAdd k) := by
        rw [mul_comm (reference.edge ()) (extension.inl (.ofAdd k)), mul_inv_cancel_right]
        rfl
  have h1 : d1 squareLaws extension reference.edge = 0 := by
    ext b f
    rw [square_d1, ha]
    exact (by decide : ∀ x : ZMod 2, x + x = 0) (b ())
  refine ⟨hd, by rw [hd]; decide, ha, h1, ⟨fun s => ?_⟩⟩
  have hc := (obstruction squareLaws extension lawful reference).mp ⟨s⟩
  obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff _).mp hc
  have hb' := congrFun hb ()
  rw [h1, hd] at hb'
  exact (by decide : (0 : ZMod 2) ≠ 1) hb'

open SHIGURE.Holonomy
open scoped SHIGURE.Holonomy.TwoCycle

/-- A section of the actual two-vertex protocol would give a square lift of the
nonidentity residue. Its edge is the cyclic coordinate of that section at the vertex exchange. -/
theorem two_cycle_section_square_lift
    (s : Equiv.Perm Bool →* Change TwoCycle.model TwoCycle.visible)
    (hs : Function.RightInverse s (projection TwoCycle.model TwoCycle.visible)) :
    ∃ (coord : Change TwoCycle.model TwoCycle.visible ≃* C4)
      (t : Lift squareLaws extension visible), t.1.edge () = coord (s TwoCycle.flip) := by
  obtain ⟨coord, vis, hπ⟩ := TwoCycle.projection_mod_two
  have hn : TwoCycle.flip ≠ 1 := fun h => Bool.noConfusion (Equiv.congr_fun h false)
  have hg : vis TwoCycle.flip = Multiplicative.ofAdd 1 := by
    apply (by decide : ∀ x : C2, x ≠ 1 → x = Multiplicative.ofAdd 1)
    exact fun h => hn (vis.injective (h.trans vis.map_one.symm))
  have ho : π (coord (s TwoCycle.flip)) = Multiplicative.ofAdd 1 := by
    apply Multiplicative.toAdd.injective
    calc
      _ = ((coord (s TwoCycle.flip)).toAdd.val : ZMod 2) :=
        (by decide : ∀ x : C4, (π x).toAdd = (x.toAdd.val : ZMod 2)) _
      _ = (vis (projection TwoCycle.model TwoCycle.visible (s TwoCycle.flip))).toAdd := (hπ _).symm
      _ = (1 : ZMod 2) := by simp only [hs TwoCycle.flip, hg, toAdd_ofAdd]
  have hsq : TwoCycle.flip * TwoCycle.flip = 1 := by ext b; cases b <;> rfl
  refine ⟨coord, ⟨⟨fun _ => coord (s TwoCycle.flip), fun _ => ho⟩, (square_iff _).2 ?_⟩, rfl⟩
  change coord (s TwoCycle.flip) * coord (s TwoCycle.flip) = 1
  rw [← coord.map_mul, ← s.map_mul, hsq, map_one, map_one]

/-- The nonzero square-law defect of Example 9.24(a) rules out a section of the
original projection in Example 9.16, evaluated on the same vertex exchange. -/
theorem cyclic_four_no_two_cycle_section_of_obstruction :
    ¬ ∃ s : Equiv.Perm Bool →* Change TwoCycle.model TwoCycle.visible,
      Function.RightInverse s (projection TwoCycle.model TwoCycle.visible) := by
  rintro ⟨s, hs⟩
  obtain ⟨_, t, _⟩ := two_cycle_section_square_lift s hs
  exact cyclicFour_obstruction.2.2.2.2.false t

/-- Over the visible identity, zero and two are square lifts in distinct gauge orbits.
The visible generator satisfies the law, whereas its chosen preimage does not. -/
theorem cyclicFour_law_and_gauge_instances :
    Satisfies squareLaws visible ∧ ¬ Satisfies squareLaws reference.edge ∧
    ∃ s t : Lift squareLaws extension (fun _ => 1),
      gaugeRelated squareLaws extension s s ∧ ¬ gaugeRelated squareLaws extension s t := by
  let s : Lift squareLaws extension (fun _ => 1) :=
    ⟨⟨fun _ => .ofAdd 0, fun _ => by change π (.ofAdd 0) = 1; decide⟩, (square_iff _).mpr (by decide)⟩
  let t : Lift squareLaws extension (fun _ => 1) :=
    ⟨⟨fun _ => .ofAdd 2, fun _ => by change π (.ofAdd 2) = 1; decide⟩, (square_iff _).mpr (by decide)⟩
  refine ⟨lawful, fun h => (by decide : ¬ (reference.edge () * reference.edge () = 1))
    ((square_iff _).mp h), s, t, (orbit_eq_iff squareLaws extension s s).mp rfl, ?_⟩
  rintro ⟨k, hk⟩
  have he := hk ()
  change (.ofAdd 2 : C4) = inclusion (.ofAdd (k ())) * 1 * (inclusion (.ofAdd (k ())))⁻¹ at he
  rw [mul_one, mul_inv_cancel] at he
  exact (by decide : (.ofAdd 2 : C4) ≠ 1) he

end CyclicFour

namespace SymmetricThree
/-- Example 9.24 uses permutations of three symbols to compute lifts by multiplying a transposition
by kernel elements. -/
abbrev S3 := Equiv.Perm (Fin 3)
/-- Additive coordinates for the cyclic kernel, in multiplicative notation. -/
abbrev C3 := Multiplicative (ZMod 3)
/-- The sign projection in Example 9.24 represents the visible group by integer units so odd
permutations lie over −1. -/
abbrev π : S3 →* ℤˣ := Equiv.Perm.sign

/-- The three-cycle generating the alternating subgroup. -/
def cycle : S3 := Equiv.swap 0 1 * Equiv.swap 1 2
/-- The transposition exchanging zero and one used as the reference lift. -/
def transposition : S3 := Equiv.swap 0 1

/-- Embed cyclic coordinates as powers of the specified three-cycle. -/
def inclusion : C3 →* S3 where
  toFun x := if x.toAdd = 0 then 1 else if x.toAdd = 1 then cycle else cycle ^ 2
  map_one' := by decide
  map_mul' x y := by fin_cases x <;> fin_cases y <;> decide

/-- The explicit cyclic kernel parametrization is faithful. -/
theorem inclusion_injective : Function.Injective inclusion := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide
/-- The image of the explicit inclusion is exactly the full projection kernel. -/
theorem inclusion_exact : inclusion.range = π.ker := by
  have hcycle : π cycle = 1 := by
    simp [cycle, Equiv.Perm.sign_swap', π]
  have hin (k : C3) : π (inclusion k) = 1 := by
    change π (if k.toAdd = 0 then 1 else if k.toAdd = 1 then cycle else cycle ^ 2) = 1
    split_ifs <;> simp [hcycle]
  have hall : ∀ t : S3, ∃ k : C3, t = inclusion k ∨ t = inclusion k * transposition := by
    letI : Fintype S3 := fintypePerm
    decide
  ext t
  change (∃ k : C3, inclusion k = t) ↔ π t = 1
  constructor
  · rintro ⟨k, rfl⟩
    exact hin k
  · intro ht
    obtain ⟨k, he | he⟩ := hall t
    · exact ⟨k, he.symm⟩
    · have hn : π transposition = -1 := Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)
      rw [he, map_mul, hin, hn, one_mul] at ht
      exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) ht)

/-- The exact extension with the indicated original projection and cyclic kernel. -/
def extension : GroupExtension C3 S3 ℤˣ :=
  ⟨inclusion, π, inclusion_injective, inclusion_exact, Equiv.Perm.sign_surjective (Fin 3)⟩

/-- Assign the nonidentity visible element to the named loop. -/
def visible : squareGraph.Edge → ℤˣ := fun _ => -1

/-- The distinct symbols zero and one make their swap a reference lift of the negative unit in
Example 9.24. -/
theorem reference_sign : π transposition = -1 := Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)

/-- The specified original group element above the nontrivial visible loop. -/
def reference : Reference extension visible := ⟨fun _ => transposition, fun _ => reference_sign⟩

/-- The square of −1 verifies the visible Law needed to compute the sign extension defect in Example
9.24. -/
theorem lawful : Satisfies squareLaws visible := by intro f; simp [squareLaws, visible, word_appendEdge, word_nil]

/-- Example 9.24(b). Conjugation negates kernel coordinates; the degree-zero differential doubles them. -/
theorem symmetricThree_differentials :
    (∀ k, act extension transposition k = -k) ∧ delta squareLaws extension lawful reference = 0 ∧
    d1 squareLaws extension reference.edge = 0 ∧
    (∀ k, d0 extension reference.edge k () = 2 • k ()) ∧
    Function.Bijective (d0 extension reference.edge) := by
  have ha (k : ZMod 3) : act extension transposition k = -k := by
    apply Multiplicative.ofAdd.injective
    apply inclusion_injective
    calc
      _ = _ := inl_act extension transposition k
      _ = inclusion (.ofAdd (-k)) := by fin_cases k <;> decide
  have hd : delta squareLaws extension lawful reference = 0 := by
    funext f
    cases f
    apply Multiplicative.ofAdd.injective
    apply inclusion_injective
    calc
      _ = _ := inl_delta squareLaws extension lawful reference ()
      _ = inclusion (.ofAdd 0) := by
        simp only [squareLaws, word_appendEdge, word_nil, mul_one, inv_one]
        decide
  have h1 : d1 squareLaws extension reference.edge = 0 := by
    ext b f
    rw [square_d1]
    change b () + act extension transposition (b ()) = 0
    rw [ha, add_neg_cancel]
  have h0 (k : squareGraph.Vertex → ZMod 3) : d0 extension reference.edge k () = 2 • k () := by
    change k () - act extension transposition (k ()) = _
    rw [ha, sub_neg_eq_add, two_nsmul]
  have invol (k : ZMod 3) : 2 • (2 • k) = k := (by decide : ∀ x : ZMod 3, 2 • (2 • x) = x) k
  have hi : Function.Involutive (d0 extension reference.edge) := by
    intro k
    funext v
    cases v
    rw [h0, h0, invol]
  exact ⟨ha, hd, h1, h0, hi.bijective⟩

/-- All sign-negative permutations satisfying the square law, indexed by the original named edge. -/
abbrev Solutions := Lift squareLaws extension visible

/-- With vanishing defect and differential, each kernel coordinate corrects the chosen transposition. -/
private theorem solution_coordinates :
    ∃ P : ZMod 3 ≃ Solutions,
      ∀ k, (P k).1.edge () = inclusion (.ofAdd k) * transposition := by
  obtain ⟨_, hd, h1, _, _⟩ := symmetricThree_differentials
  obtain ⟨T, hT⟩ := solutions squareLaws extension lawful reference
  let c : ZMod 3 ≃ {b // d1 squareLaws extension reference.edge b =
      -delta squareLaws extension lawful reference} :=
    { toFun := fun k => ⟨fun _ => k, by rw [hd, h1]; simp⟩
      invFun := fun b => b.1 ()
      left_inv := fun _ => rfl
      right_inv := fun b => Subtype.ext (funext fun | () => rfl) }
  refine ⟨c.trans T, fun k => ?_⟩
  exact congrArg (fun r : Reference extension visible => r.edge ()) (hT (c k))

/-- The negative unit determines a group splitting and its square law. -/
private def splitSolution (s : extension.Splitting) : Solutions :=
  ⟨⟨fun _ => s (-1), fun _ => s.rightHom_splitting (-1)⟩,
    (square_iff _).mpr (by
      change s (-1) * s (-1) = 1
      rw [← map_mul]
      simp)⟩

/-- A square lift extends to a splitting by sending the identity to the identity. -/
private def splittingEquiv : extension.Splitting ≃ Solutions where
  toFun := splitSolution
  invFun t :=
    { toFun := fun u => if u = 1 then 1 else t.1.edge ()
      map_one' := by simp
      map_mul' := by
        intro u v
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or v with rfl | rfl <;>
          simp [show (-1 : ℤˣ) ≠ 1 by decide, (square_iff _).mp t.2]
      rightInverse_rightHom := by
        intro u
        rcases Int.units_eq_one_or u with rfl | rfl
        · simp
        · simp only [if_neg (by decide : (-1 : ℤˣ) ≠ 1)]
          exact t.1.over () }
  left_inv s := by
    apply DFunLike.ext
    intro u
    change (if u = 1 then 1 else s (-1)) = s u
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [show (-1 : ℤˣ) ≠ 1 by decide]
  right_inv t := by
    apply Subtype.ext
    cases t with
    | mk t ht =>
      cases t with
      | mk a ha => congr

/-- Example 9.24(b). The three transpositions form one free conjugacy orbit, with trivial H⁰ and H¹. -/
theorem symmetricThree_transpositions :
    Nat.card Solutions = 3 ∧
    (∀ t : S3, (∃ s : Solutions, s.1.edge () = t) ↔
      t = Equiv.swap 0 1 ∨ t = Equiv.swap 0 2 ∨ t = Equiv.swap 1 2) ∧
    (∀ s t : Solutions, ∃! k : ZMod 3,
      t.1.edge () = inclusion (.ofAdd k) * s.1.edge () * (inclusion (.ofAdd k))⁻¹) ∧
    Subsingleton ((d1 squareLaws extension reference.edge).ker ⧸ boundaries squareLaws extension reference) ∧
    Subsingleton (d0 extension reference.edge).ker ∧
    Nat.card extension.Splitting = 3 ∧ Subsingleton extension.ConjClasses := by
  obtain ⟨P, hP⟩ := solution_coordinates
  have hc : Nat.card Solutions = 3 := by
    rw [← Nat.card_congr P, Nat.card_zmod]
  have ht (t : S3) : (∃ s : Solutions, s.1.edge () = t) ↔
      t = Equiv.swap 0 1 ∨ t = Equiv.swap 0 2 ∨ t = Equiv.swap 1 2 := by
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨k, rfl⟩ := P.surjective s
      rw [hP]
      fin_cases k <;> decide
    · rintro (rfl | rfl | rfl)
      · exact ⟨P 0, (hP 0).trans (by decide)⟩
      · exact ⟨P 1, (hP 1).trans (by decide)⟩
      · exact ⟨P 2, (hP 2).trans (by decide)⟩
  have hg (s t : Solutions) : ∃! k : ZMod 3,
      t.1.edge () = inclusion (.ofAdd k) * s.1.edge () * (inclusion (.ofAdd k))⁻¹ := by
    obtain ⟨i, rfl⟩ := P.surjective s
    obtain ⟨j, rfl⟩ := P.surjective t
    simp only [hP]
    let val (k : ZMod 3) := inclusion (.ofAdd k) * transposition
    let conj (k : ZMod 3) (g : S3) := inclusion (.ofAdd k) * g * (inclusion (.ofAdd k))⁻¹
    exact (by dsimp [val, conj]; decide : ∀ i j : ZMod 3, ∃ k : ZMod 3, val j = conj k (val i) ∧
      ∀ l : ZMod 3, val j = conj l (val i) → l = k) i j
  have hb := symmetricThree_differentials.2.2.2.2
  refine ⟨hc, ht, hg, ?_, ?_, (Nat.card_congr splittingEquiv).trans hc, ?_⟩
  · have hr := AddMonoidHom.range_eq_top.mpr hb.surjective
    rw [boundaries, hr, AddSubgroup.comap_top]
    exact QuotientAddGroup.subsingleton_quotient_top
  · refine ⟨fun x y => Subtype.ext (hb.injective ?_)⟩
    exact x.property.trans y.property.symm
  · constructor
    intro x y
    refine Quotient.inductionOn₂ x y fun s t => Quotient.sound ?_
    obtain ⟨k, hk, _⟩ := hg (splitSolution t) (splitSolution s)
    refine ⟨.ofAdd k, funext fun u => ?_⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · exact hk

end SymmetricThree
end
end SHIGURE.AbelianKernelLifts
