import Formal.SHIGURE.Part6.RepairObservation.Linear.SectionFactor
import Formal.SHIGURE.Part6.RepairObservation.Linear.Native

/-! # A common section for the original repair objects

## Implementation notes

Theorem 21.4 on the differential of Proposition 21.2. A numerical
answer is a full permitted cochain, independently of the input. Its
realization as a repair depends on the original input. Record the
cochain by the ratios of the actual lifts, so the comparison does not
require any finite coordinate chart.
-/

namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver Freeze Space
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
  (S : Set L.Candidate)

local notation "A" => F.correctionProblem L k lin C fixed aff S
open Query Query.Decision

include same

/-- A correction satisfies (21.4) precisely when it can be read off
as the ratios of lifts of a repair at this input. -/
theorem valid_some_iff_repair (v : P) (h : edges L (R := F.op 0) k S) :
    (A).Valid v (some h) ↔ ∃ R : Repair (F.frame v) L S, R.coord = h.val := by
  rw [Correction.valid_some]
  let φ := F.repairObjects L k lin same C fixed aff S v
  constructor
  · intro e
    let R := φ (EquationAction.points _ _ _ _ ⟨h, e⟩)
    exact ⟨R, (R.coord_unique _ rfl).symm⟩
  · rintro ⟨R, eq⟩
    have he : EquationAction.value (φ.symm R) = h := Subtype.ext eq
    rw [← he]
    exact EquationAction.equation _

/-- One section on the image works for every sufficient collection of
scalar readings satisfying (21.5). At each input, the decoder either
names the exact ratios in an actual repair or excludes all repairs. -/
theorem uniform_repair_decoder :
    ∃ σ : (A).D.range →ₗ[k] edges L (R := F.op 0) k S,
      (A).D.rangeRestrict.comp σ = LinearMap.id ∧
      ∀ (I : Type*) [AddCommGroup I] [Module k I] (T : P →ₗ[k] I) (s : I)
        (J : Type*) (probe : J → P →ₗ[k] k) (t : Set J),
        T.ker ⊓ (Correction.measurement probe t).ker ≤ (A).B.ker →
        let o := observe (Correction.ask {v | T v = s} probe) t
        ∃! g : Set.range o → Option (edges L (R := F.op 0) k S), ∀ x,
          let z := g (Set.rangeFactorization o x)
          z = Correction.sectionOutput (A).D σ ((A).rhs x.val) ∧
          z.elim (¬ Nonempty (Repair (F.frame x.val) L S))
            (fun h => ∃ R : Repair (F.frame x.val) L S, R.coord = h.val) := by
  obtain ⟨σ, split, acts⟩ := (A).exists_uniform_section
  refine ⟨σ, split, ?_⟩
  intro I _ _ T s J probe t enough o
  obtain ⟨g, hg, unique⟩ := acts I T s J probe t enough
  have cmp (v : P) (z : Option (edges L (R := F.op 0) k S)) :
      (A).Valid v z ↔ z.elim (¬ Nonempty (Repair (F.frame v) L S))
        (fun h => ∃ R : Repair (F.frame v) L S, R.coord = h.val) := by
    cases z with
    | some h => exact F.valid_some_iff_repair L k lin same C fixed aff S v h
    | none => exact (F.repair_iff L k lin same C fixed aff S v).not.symm
  exact ⟨g, fun x => ⟨(hg x).1, (cmp _ _).mp (hg x).2⟩,
    fun f hf => unique f fun x => ⟨(hf x).1, (cmp _ _).mpr (hf x).2⟩⟩

end SHIGURE.Ariadne.InputFamily
