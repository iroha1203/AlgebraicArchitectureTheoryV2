import Formal.SHIGURE.Part7.FiniteDetermination.RepairCochains
import Formal.SHIGURE.Part6.RepairObservation.Network.Equivalence

/-! # Recovering all physical comparisons from the tables in Theorem 23.2

## Implementation notes

First decode into the action on the original cochains. Then apply the
actual equivalence of Proposition 21.2. The formulas on objects and
arrows specify the operations and every vertical component. Passing to
automorphisms gives a group isomorphism from the computed stabilizer
parameters at any prescribed actual repair, independently of any choice
of a representative in a connected component.
-/

namespace SHIGURE.RepairMatrices.System

open CategoryTheory Matrix

/-- In any realization of the computed groupoid, the same parameters describe every
automorphism group. The isomorphism takes each parameter to the image of its computed arrow. -/
theorem transport_aut {K : Type*} [Field K] [DecidableEq K] {v f e d m : ℕ}
    (S : System K v f e d m) (hd : ∀ t, S.D *ᵥ (S.action *ᵥ t) = 0) {r : Fin m → K}
    {C : Type*} [Category C] (Φ : S.Action hd r ≌ C) (x : S.Action hd r) :
    ∃ τ : Multiplicative (Fin (nullity S.action) → K) ≃* Aut (Φ.functor.obj x),
      ∀ t, (τ t).hom = Φ.functor.map (S.autCoordinates hd x t).hom :=
  ⟨(S.autCoordinates hd x).trans
    (Φ.fullyFaithfulFunctor.autMulEquivOfFullyFaithful x), fun _ => rfl⟩

end SHIGURE.RepairMatrices.System

namespace SHIGURE.Ariadne.InputFamily

open CategoryTheory Quiver Matrix Freeze Space EquationAction RepairMatrices Correction

universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} (F : InputFamily P K p q X) (L : Layout K)
  (k : Type o) [Field k] [AddCommGroup P] [Module k P]
  [∀ x, Module k ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : k) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)
  (C : P →ₗ[k] (F.op 0).C2 K)
  (fixed : ∀ v, L.P.Fixed (F.frame v))
  (aff : ∀ v, (F.frame v).delta = (F.frame 0).delta + C v)
  (S : Set L.Candidate) (v : P)
  {nv nf ne nh ny : ℕ}
  (a : (F.op 0).C0 ≃ₗ[k] (Fin nv → k))
  (c : L.P.C0 (F.op 0) ≃ₗ[k] (Fin nf → k))
  (z : (F.op 0).C1 ≃ₗ[k] (Fin ne → k))
  (b : edges L (R := F.op 0) k S ≃ₗ[k] (Fin nh → k))
  (y : G2 k L.P (F.op 0) ≃ₗ[k] (Fin ny → k))

local notation "R" => F.rhs L k C fixed aff v

local notation "M" => F.repairSystem L k lin S a c z b y

variable [DecidableEq k]

local notation "χ" => F.repair_matrix_chain L k lin S a c z b y
local notation "Ω" => RepairMatrices.System.Action (M) (χ) (y (R))
local notation "Ξ" => F.equivalence L k lin same C fixed aff S v

include same in
/-- Theorem 23.2 and Proposition 21.2. The computed groupoid recovers the actual repairs
bijectively on objects and on every hom set. It preserves all primitive operations and
each vertical reidentification. -/
theorem repair_matrix_equivalence :
    ∃ Φ : (Ω) ≌ Repair (F.frame v) L S,
      Function.Bijective Φ.functor.obj ∧
      (∀ x x', Function.Bijective (Φ.functor.map (X := x) (Y := x'))) ∧
      (∀ x e, (Φ.functor.obj x).op e =
        (F.op v).base e ≫ (F.op v).act ((b.symm (value x)).val e)) ∧
      (∀ x x' (g : x ⟶ x') (w : V), (Φ.functor.map g).app w =
        (F.op v).vertical (a.symm ((M).vertexBasis *ᵥ label g) w)) := by
  obtain ⟨G, hg, ho, hm⟩ := F.repair_matrix_action L k lin C fixed aff S v a c z b y
  let Φ := G.trans (Ξ)
  refine ⟨Φ, (F.repairObjects L k lin same C fixed aff S v).bijective.comp hg,
    fun x x' => (Φ.fullyFaithfulFunctor.homEquiv (X := x) (Y := x')).bijective, ?_, ?_⟩
  · intro x e
    rw [← ho]
    exact F.repairObjects_op L k lin same C fixed aff S v _ e
  · intro x x' g w
    rw [← hm x x' g]
    exact F.equivalence_app L k lin same C fixed aff S v _ w

include same C fixed aff in
/-- At each actual repair, the additive parameters of the saved stabilizer basis are
isomorphic to the full automorphism group, preserving the vertical component at every vertex. -/
theorem repair_matrix_automorphisms (A' : Repair (F.frame v) L S) :
    ∃ τ : Multiplicative (Fin (nullity (M).action) → k) ≃* Aut A',
      ∀ (t : Fin (nullity (M).action) → k) (w : V), ((τ (.ofAdd t)).hom).app w =
        (F.op v).vertical (a.symm ((M).stabilizerBasis *ᵥ t) w) := by
  obtain ⟨Φ, hf, _, _, hm⟩ :=
    F.repair_matrix_equivalence L k lin same C fixed aff S v a c z b y
  obtain ⟨x, rfl⟩ := hf.surjective A'
  obtain ⟨τ, hτ⟩ := (M).transport_aut (χ) Φ x
  refine ⟨τ, fun t w => ?_⟩
  rw [hτ, hm, (M).autCoordinates_vertex (χ) x t]

end SHIGURE.Ariadne.InputFamily
