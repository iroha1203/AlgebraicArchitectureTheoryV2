import Formal.SHIGURE.Part5.Arithmetic.ResidueRecover

/-!
# 定理C.5　整数修復の行列判定

## Implementation notes

係数変更後の行列の像で述べる。逆向きでは各素数冪に別の解を許し、同じ整数解からの還元であるという仮定を置かない。
-/

open Matrix
noncomputable section
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix J I ℤ) (z : J → ℤ)
    (R : Type*) [Field R] [CharZero R]

omit [Fintype J] [DecidableEq J] in
/-- 定理C.5 の必要条件。整数解を任意の可換環へ送る。 -/
theorem reduce_solution (S : Type*) [CommRing S] (x : I → ℤ) (hx : A *ᵥ x = z) :
    A.map (Int.castRingHom S) *ᵥ ((Int.castRingHom S) ∘ x) = fun j => (z j : S) := by
  subst z
  exact funext fun j => ((Int.castRingHom S).map_mulVec A x j).symm

/-- 定理C.5 の有限な行列判定。実数を含む標数零体を使える。 -/
theorem repair_iff_finite :
    (∃ a, A *ᵥ a = z) ↔
      (∃ x : I → R, A.map (Int.castRingHom R) *ᵥ x = fun j => (z j : R)) ∧
      ∀ p : (modulus A).primeFactors, ∃ x : I → ZMod (primePart (modulus A) p),
        A.map (Int.castRingHom _) *ᵥ x = fun j => (z j : ZMod (primePart (modulus A) p)) := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨⟨_, reduce_solution A z R a ha⟩,fun _ => ⟨_,reduce_solution A z _ a ha⟩⟩
  · rintro ⟨h,t⟩
    choose s hs using t
    exact ⟨recover A z s,recover_spec A z s h hs⟩

/-- 定理C.5 の行列判定を本文の全ての素数冪の記法で表す。 -/
theorem repair_iff_prime_powers :
    (∃ a, A *ᵥ a = z) ↔
      (∃ x : I → R, A.map (Int.castRingHom R) *ᵥ x = fun j => (z j : R)) ∧
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ modulus A → ¬ p ^ (α + 1) ∣ modulus A →
        ∃ x : I → ZMod (p ^ α), A.map (Int.castRingHom _) *ᵥ x =
          fun j => (z j : ZMod (p ^ α)) := by
  rw [repair_iff_finite A z R]
  exact and_congr_right' (primePart_iff (modulus A) (modulus_pos A).ne'
    (fun g => ∃ x : I → ZMod g, A.map (Int.castRingHom _) *ᵥ x = fun j => (z j : ZMod g)))

/-- 定理C.5 で法1なら合同条件は空である。 -/
theorem repair_iff_of_one (h : modulus A = 1) :
    (∃ a, A *ᵥ a = z) ↔
      (∃ x : I → R, A.map (Int.castRingHom R) *ᵥ x = fun j => (z j : R)) := by
  rw [repair_iff_finite A z R,h]
  exact and_iff_left (forall_primePart_one
    (fun g => ∃ x : I → ZMod g, A.map (Int.castRingHom _) *ᵥ x = fun j => (z j : ZMod g)))

end SHIGURE.IntegerRegulator
