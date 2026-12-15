import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialStage

/-!
# Action on polynomial stages (C.1)

Implementation notes. A monotone function c takes the number of innermost
layers retained in the source to their number in the target. For a new
generator, first map its label, then insert as many names as the increase
of c prescribes. A zero increase evaluates one polynomial layer.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
open MvPolynomial
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The algebra homomorphism determined by the layer counts. The equation
at the endpoint avoids transporting through equalities of algebra objects. -/
def act (c : ℕ →o ℕ) (z : c 0 = 0) :
    ∀ (n m : ℕ), c n = m → stage A n →ₐ[k] stage A m
  | 0, m, e => by
    obtain rfl : m = 0 := e.symm.trans z
    exact AlgHom.id _ _
  | n+1, m, e =>
    aeval (fun x => names A ((c.monotone (Nat.le_succ n)).trans_eq e)
      (act c z n (c n) rfl x))

variable {c d : ℕ →o ℕ} (z : c 0 = 0) {n m l : ℕ}

/-- The map on the augmented term is the identity. -/
theorem act_zero (x : stage A 0) : act A c z 0 0 z x = x := by
  simp [act]

/-- Generator formula for the action in Appendix C.1. -/
theorem act_name (e : c (n+1) = m) (x : stage A n) :
    act A c z (n+1) m e (name A n x) =
      names A ((c.monotone (Nat.le_succ n)).trans_eq e) (act A c z n (c n) rfl x) := by
  rw [act]
  exact aeval_X _ _

/-- Mapping a string of names is governed by the two endpoint counts. -/
theorem act_names {i j : ℕ} (h : i ≤ n) (ei : c i = j) (en : c n = m)
    (x : stage A i) :
    act A c z n m en (names A h x) =
      names A (ei.symm.trans_le ((c.monotone h).trans_eq en)) (act A c z i j ei x) := by
  subst j m
  induction h with
  | refl => rw [names_refl, names_refl]
  | @step n h ih =>
    rw [names_succ A h, act_name, ih]
    exact (Nat.leRecOn_trans (C := fun r => stage A r) (c.monotone h)
      (c.monotone (Nat.le_succ n)) (next := fun {_} y => name A _ y) _).symm

/-- The generator formula with a specified intermediate stage. -/
theorem act_name_of_eq (ei : c n = l) (en : c (n+1) = m) (x : stage A n) :
    act A c z (n+1) m en (name A n x) =
      names A (ei.symm.trans_le ((c.monotone (Nat.le_succ n)).trans_eq en))
        (act A c z n l ei x) := by
  subst l
  exact act_name A z en x

/-- A map from a non-augmented stage is determined by its values on names. -/
theorem stage_ext {f g : stage A (n+1) →ₐ[k] stage A m}
    (h : ∀ x, f (name A n x) = g (name A n x)) : f = g :=
  MvPolynomial.algHom_ext h

/-- Only the counts up to the source stage matter. -/
theorem act_congr (w : d 0 = 0) (e : c n = m) (e' : d n = m)
    (h : ∀ i, i ≤ n → c i = d i) : act A c z n m e = act A d w n m e' := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := e.symm.trans z
    exact AlgHom.ext fun x => (act_zero A z x).trans (act_zero A w x).symm
  | succ n ih =>
    apply stage_ext
    intro x
    have hn := h n (Nat.le_succ n)
    rw [act_name_of_eq A z hn, act_name A w,
      ih hn rfl (fun i hi => h i (Nat.le.step hi))]

/-- Keeping exactly one copy of each layer gives the identity. -/
theorem act_id (n : ℕ) : act A (OrderHom.id : ℕ →o ℕ) rfl n n rfl = AlgHom.id _ _ := by
  induction n with
  | zero => exact AlgHom.ext fun x => act_zero A rfl x
  | succ n ih =>
    apply stage_ext
    intro x
    rw [act_name_of_eq A rfl (show (OrderHom.id : ℕ →o ℕ) n = n from rfl), ih]
    exact Nat.leRecOn_succ' (C := fun r => stage A r) (next := fun {_} y => name A _ y) x

/-- Compatibility of the polynomial algebra maps with composition of counts. -/
theorem act_comp (w : d 0 = 0) (e : c n = m) (e' : d m = l) :
    (act A d w m l e').comp (act A c z n m e) =
      act A (d.comp c) ((congrArg d z).trans w) n l ((congrArg d e).trans e') := by
  induction n generalizing m l with
  | zero =>
    obtain rfl : m = 0 := e.symm.trans z
    obtain rfl : l = 0 := e'.symm.trans w
    apply AlgHom.ext
    intro x
    rw [AlgHom.comp_apply, act_zero, act_zero, act_zero]
  | succ n ih =>
    apply stage_ext
    intro x
    rw [AlgHom.comp_apply, act_name A z, act_names A w _ rfl, act_name A (c := d.comp c)]
    exact congrArg (names A _) (DFunLike.congr_fun (ih rfl rfl) x)

end SHIGURE.PolynomialResolution
