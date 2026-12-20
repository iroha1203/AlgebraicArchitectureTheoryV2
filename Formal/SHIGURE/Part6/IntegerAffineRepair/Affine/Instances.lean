import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Network
import Formal.SHIGURE.Part6.RepairObservation.Network.Fixed
import Formal.SHIGURE.Part4.Ariadne.ScopeData

/-! # Scoped affine networks as integral correction systems

Construction 21.1, Setting 21.22. The allowed edges are those always
allowed together with the specified candidates of the original layout.
The input subgroup is the common kernel of the fixed and three-cell
tests restricted by the known additive information.

## Implementation notes

The known observation may live only on the admissible input subgroup.
Taking the image of its kernel under the subgroup inclusion avoids any
extension of that observation to the ambient integer lattice. The
general existence theorem obtains coordinate orders from finiteness.
The matrix construction itself takes explicit orders, so a caller can
supply the same coordinates as the finite integer solver.
-/

namespace SHIGURE.Correction.Integral

open Ariadne Ariadne.Network Matrix
universe w t u l
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,u,l} V} {n d : ℕ}

/-- Convert the integer automorphism of an edge into an invertible
integer matrix using the forward and reverse actions on basis vectors. -/
def edgeMatrix (M : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)) : (Matrix (Fin d) (Fin d) ℤ)ˣ where
  val := LinearMap.toMatrix' M.toLinearMap
  inv := LinearMap.toMatrix' M.symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg LinearMap.toMatrix' (LinearMap.ext fun x => M.apply_symm_apply x)
  inv_val := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg LinearMap.toMatrix' (LinearMap.ext fun x => M.symm_apply_apply x)

variable (D : Primitives ℤ (Fin n → ℤ) (Fin d → ℤ) K) (L : Layout K) (S : Set L.Candidate)

/-- The edge in (21.2) in the original integer state coordinates. -/
theorem edge_matrix_apply (v : Fin n → ℤ) (e : Edge V) (z : Fin d → ℤ) :
    D.edge v e z = (edgeMatrix (D.M e)).val *ᵥ z + D.t₀ e + D.T v e := by
  rw [D.edge_apply, edgeMatrix, LinearMap.toMatrix'_mulVec]
  rfl

/-- The support for translations in (21.1), retaining all always
allowed edges and the selected candidates of the given layout. -/
def permitted : Set (Edge V) := L.always ∪ Subtype.val '' S

/-- The support of the decoded shifts agrees with the fixed and
forbidden coordinate conditions in Construction 21.1. -/
theorem zero_off_permitted_iff (h : Edge V → Fin d → ℤ) :
    (∀ e ∉ permitted L S, h e = 0) ↔
      (∀ e ∈ L.P.edges, h e = 0) ∧ (∀ e : L.Candidate, e ∉ S → h e.val = 0) := by
  constructor
  · intro hz
    refine ⟨fun e he => hz e ?_, fun e he => hz e.val ?_⟩
    · rintro (ha | ⟨i, _, rfl⟩)
      · exact ha.1 he
      · exact L.outside i.val i.property he
    · rintro (ha | ⟨i, hi, eq⟩)
      · exact L.disjoint e ha
      · exact he ((Subtype.ext eq : i = e) ▸ hi)
  · rintro ⟨fixed, outside⟩ e he
    by_cases hfix : e ∈ L.P.edges
    · exact fixed e hfix
    rcases (L.partition e).mp hfix with a | a
    · exact (he (.inl a)).elim
    · exact outside ⟨e, a⟩ (fun hs => he (.inr ⟨_, hs, rfl⟩))

variable {I : Type*} [AddCommGroup I] (Q : D.input L.P →+ I) (v₀ : D.input L.P)

/-- Embed the kernel of the known information into the ambient lattice.
The map is allowed to have a nontrivial kernel and a torsion target. -/
def knownDirections : AddSubgroup (Fin n → ℤ) :=
  Q.ker.map (D.input L.P).subtype.toAddMonoidHom

/-- The whole coset, with no restriction to a list of sample inputs,
is exactly the fiber of the given information. -/
theorem known_iff (v : Fin n → ℤ) :
    v - v₀.val ∈ knownDirections D L Q ↔
      ∃ y : D.input L.P, y.val = v ∧ Q y = Q v₀ := by
  constructor
  · rintro ⟨t, ht, he⟩
    refine ⟨v₀ + t, ?_, ?_⟩
    · change t.val = v - v₀.val at he
      change v₀.val + t.val = v
      rw [he, add_sub_cancel]
    · rw [map_add, AddMonoidHom.mem_ker.mp ht, add_zero]
  · rintro ⟨y, rfl, e⟩
    refine ⟨y - v₀, ?_, rfl⟩
    change Q (y - v₀) = 0
    rw [map_sub, e, sub_self]

/-- The raw input subgroup of the integral system implements the
fixed laws and the three-cell comparisons on actual integer states. -/
theorem input_laws
    (align : ∀ f, linearPart D.M (K.left f) = linearPart D.M (K.right f))
    (fixed : ∀ f ∈ L.P.faces, D.delta 0 f = 0)
    (pasted : tripleMap D.M K D.c₀ = 0)
    {v : Fin n → ℤ} (hv : v - v₀.val ∈ knownDirections D L Q) :
    (∀ f ∈ L.P.faces, ∀ z,
      D.compare v f (evaluate D.M (D.translations v) (K.left f) z) =
        evaluate D.M (D.translations v) (K.right f) z) ∧
    (∀ g z, scriptValue D.M K (D.comparisons v) (K.upper g) + z =
      scriptValue D.M K (D.comparisons v) (K.lower g) + z) := by
  obtain ⟨y, rfl, _⟩ := (known_iff D L Q v₀ v).mp hv
  exact (D.mem_input_iff_laws L.P align fixed pasted _).mp y.property

/-- Setting 21.22 from the finite integer network of Construction 21.1.
The coordinates are obtained from finiteness. Every supported shift is
represented once, and concrete solutions agree with all actual laws. -/
theorem exists_system [Finite (Edge V)] [Finite K.F]
    (align : ∀ f, linearPart D.M (K.left f) = linearPart D.M (K.right f)) :
    ∃ (p q : ℕ) (P : Data n p q)
      (T : (Fin p → ℤ) →ₗ[ℤ] (Edge V → Fin d → ℤ)),
      (∀ v, v ∈ P.F ↔ ∃ y : D.input L.P, y.val = v ∧ Q y = Q v₀) ∧
      (∀ h, (∃! a, T a = h) ↔
        (∀ e ∈ L.P.edges, h e = 0) ∧ (∀ e : L.Candidate, e ∉ S → h e.val = 0)) ∧
      (∀ v a, P.E.Valid v (some a) ↔ ∀ f z,
        D.compare v f (evaluate D.M (D.translations v + T a) (K.left f) z) =
          evaluate D.M (D.translations v + T a) (K.right f) z) := by
  classical
  obtain ⟨p, ⟨c⟩⟩ := Finite.exists_equiv_fin (↥(permitted L S) × Fin d)
  obtain ⟨q, ⟨r⟩⟩ := Finite.exists_equiv_fin (K.F × Fin d)
  let N := knownDirections D L Q
  refine ⟨p, q, system D (permitted L S) c.symm r.symm v₀.val N,
    decode (permitted L S) c.symm, ?_, ?_, ?_⟩
  · exact known_iff D L Q v₀
  · exact fun h => (existsUnique_decode_iff (permitted L S) c.symm h).trans
      (zero_off_permitted_iff L S h)
  · exact valid_iff_laws D (permitted L S) c.symm r.symm v₀.val N align

end SHIGURE.Correction.Integral
