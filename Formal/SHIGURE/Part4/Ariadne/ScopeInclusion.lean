import Formal.SHIGURE.Part4.Ariadne.ScopeData

/-! # Inclusions of permission sets in Definition 11.4

## Implementation notes

Equation (11.4) places all scopes inside the same cochain groups of
Construction 11.2. Use subgroup inclusions so that enlarging a scope
preserves the original coordinates as required in Theorem 11.5.
Indexing products by permitted edges would require extension by zero
at each enlargement. In degree zero the full scope recovers the
relative group because restriction commutes with the differential.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}

namespace Layout
variable (L : Layout K) (R : Selection p q X) {S T U : Set L.Candidate}

/-- In (11.4), each candidate forbidden in `T` was already forbidden in `S`. -/
theorem C1_mono (h : S ⊆ T) : L.C1 R S ≤ L.C1 R T := by
  intro a ha
  exact ⟨ha.1, fun e he => ha.2 e (fun hs => he (h hs))⟩

/-- The inverse image in (11.4) carries the edge inclusion to degree zero. -/
theorem C0_mono (h : S ⊆ T) : L.C0 R S ≤ L.C0 R T :=
  inf_le_inf le_rfl (AddSubgroup.comap_mono (f := R.d0) (L.C1_mono R h))

/-- Enlarge the permission set of a vertex reidentification in Definition 11.4. -/
def inc0 (h : S ⊆ T) : L.C0 R S →+ L.C0 R T :=
  AddSubgroup.inclusion (L.C0_mono R h)

/-- Enlarge the permission set of an edge correction in Definition 11.4. -/
def inc1 (h : S ⊆ T) : L.C1 R S →+ L.C1 R T :=
  AddSubgroup.inclusion (L.C1_mono R h)

/-- The vertex coordinates used for reidentification survive `inc0` unchanged. -/
theorem inc0_val (h : S ⊆ T) (b : L.C0 R S) : (L.inc0 R h b).val = b.val := rfl

/-- The correction on every edge, including newly permitted edges, survives `inc1`. -/
theorem inc1_val (h : S ⊆ T) (a : L.C1 R S) : (L.inc1 R h a).val = a.val := rfl

/-- Distinct relative vertex assignments remain distinct under `inc0`. -/
theorem inc0_injective (h : S ⊆ T) : Function.Injective (L.inc0 R h) :=
  AddSubgroup.inclusion_injective (L.C0_mono R h)

/-- Distinct relative corrections remain distinct under `inc1`. -/
theorem inc1_injective (h : S ⊆ T) : Function.Injective (L.inc1 R h) :=
  AddSubgroup.inclusion_injective (L.C1_mono R h)

/-- The identity inclusion acts trivially on the vertex group of (11.4). -/
theorem inc0_refl (b : L.C0 R S) : L.inc0 R (Set.Subset.refl S) b = b := rfl

/-- The identity inclusion acts trivially on the edge group of (11.4). -/
theorem inc1_refl (a : L.C1 R S) : L.inc1 R (Set.Subset.refl S) a = a := rfl

/-- Enlarging permissions through an intermediate scope gives the same `inc0`. -/
theorem inc0_trans (h : S ⊆ T) (k : T ⊆ U) (b : L.C0 R S) :
    L.inc0 R k (L.inc0 R h b) = L.inc0 R (h.trans k) b := rfl

/-- Enlarging permissions through an intermediate scope gives the same `inc1`. -/
theorem inc1_trans (h : S ⊆ T) (k : T ⊆ U) (a : L.C1 R S) :
    L.inc1 R k (L.inc1 R h a) = L.inc1 R (h.trans k) a := rfl

/-- With every candidate permitted, (11.4) requires only vanishing on fixed edges. -/
theorem C1_univ : L.C1 R Set.univ = L.P.rel1 R := by
  ext a
  rw [L.mem_C1]
  exact ⟨And.left, fun ha => ⟨ha, fun e he => (he (Set.mem_univ e)).elim⟩⟩

/-- At full permission, closure of the fixed part makes the inverse image
condition in (11.4) automatic for every relative vertex cochain. -/
theorem C0_univ : L.C0 R Set.univ = L.P.rel0 R := by
  ext b
  rw [L.mem_C0, L.C1_univ R]
  refine ⟨And.left, fun hb => ⟨hb, ?_⟩⟩
  change L.P.cut1 R (R.d0 b) = 0
  rw [← L.P.d0_cut R, show L.P.cut0 R b = 0 from hb, map_zero]

end Layout
end SHIGURE.Ariadne
