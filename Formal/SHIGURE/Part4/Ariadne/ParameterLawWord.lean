import Formal.SHIGURE.Part4.Ariadne.ParameterLawEdge

/-! # The translation part of a path in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y z : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))

/-- Transport a symbolic translation by a known linear isomorphism. -/
def push (g : A ≃ₗ[k] A) (a : P →ᵃ[k] A) : P →ᵃ[k] A :=
  g.toLinearMap.toAffineMap.comp a

/-- Transport agrees with evaluating the vector first. -/
theorem push_apply (g : A ≃ₗ[k] A) (a : P →ᵃ[k] A) : push g a v = g (a v) := rfl

/-- The affine translation is computed recursively without any observed value. -/
def drift {x : V} : ∀ {y : V}, Path x y → (P →ᵃ[k] A)
  | _, .nil => 0
  | _, @Path.cons _ _ _ y z a e => push (M ⟨y,z,e⟩) (drift a) + d ⟨y,z,e⟩

/-- Read the recursively computed translation at the end of a path. -/
theorem drift_cons (a : Path x y) (e : y ⟶ z) :
    drift M d (a.cons e) = push (M ⟨y,z,e⟩) (drift M d a) + d ⟨y,z,e⟩ := rfl

/-- Theorem 11.11. Evaluating at the zero vector of the *state*
space computes the translation. The parameter remains arbitrary. -/
theorem drift_eq (a : Path x y) :
    drift M d a v = word (ref M d v) a 0 := by
  induction a with
  | nil => rfl
  | @cons y z a e h =>
    rw [drift_cons, word_cons]
    change M ⟨y,z,e⟩ (drift M d a v) + d ⟨y,z,e⟩ v =
      ref M d v ⟨y,z,e⟩ (word (ref M d v) a 0)
    rw [h, ref_apply]

/-- Composing two arbitrary words acts on the translation of the
first word by the core of the second before adding its translation. -/
theorem drift_comp (a : Path x y) (b : Path y z) :
    drift M d (a.comp b) = push (core M b) (drift M d a) + drift M d b := by
  apply AffineMap.ext
  intro v
  change drift M d (a.comp b) v = core M b (drift M d a v) + drift M d b v
  rw [drift_eq, drift_eq, drift_eq, ← word_linear M d v]
  have h : word (ref M d v) (a.comp b) = word (ref M d v) b * word (ref M d v) a :=
    Operations.path_comp (operations (ref M d v)) a b
  rw [h]
  exact evaluate (word (ref M d v) b) (word (ref M d v) a 0)

end SHIGURE.Ariadne.AffineFamily
