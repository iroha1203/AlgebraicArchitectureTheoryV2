import Formal.SHIGURE.Part6.RepairObservation.Conservation.Subquotients
import Formal.SHIGURE.Part4.Ariadne.FreezeFieldData

/-! # Frozen edge coordinates in the actual complex of (11.4)

## Implementation notes

A candidate includes its name, so parallel edges survive independently.
The projection forgets both the always allowed edges and the selected
candidates. Extension by zero proves surjectivity and is used only in
the proof, without a finiteness or decidability hypothesis.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open CategoryTheory Quiver Freeze
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (S : Set L.Candidate)

/-- The candidates frozen by the indicated scope. -/
abbrev Frozen := {e : L.Candidate // e ∉ S}

/-- The full product of the groups at the targets of frozen edges. -/
abbrev Values (R : Selection p q X) := ∀ e : Frozen L S, R.A e.val.val.2.1

/-- Restrict the original relative edge cochain to the frozen coordinates. -/
def restrictFrozen (R : Selection p q X) :
    L.C1 R Set.univ →+ Values L S R :=
  AddMonoidHom.mk' (fun h e => h.val e.val.val) (fun _ _ => rfl)

/-- Evaluation retains precisely the indicated edge coordinate. -/
theorem restrictFrozen_apply (h : L.C1 R Set.univ) (e : Frozen L S) :
    restrictFrozen L S R h e = h.val e.val.val := rfl

/-- Arbitrary frozen values extend to a full relative cochain by zero. -/
theorem restrictFrozen_onto (R : Selection p q X) :
    Function.Surjective (restrictFrozen L S R) := by
  classical
  intro f
  let h : R.C1 := fun e =>
    if he : e ∈ L.candidates then
      if hs : (⟨e, he⟩ : L.Candidate) ∈ S then 0 else f ⟨⟨e, he⟩, hs⟩
    else 0
  have fixed : h ∈ L.P.rel1 R := by
    change L.P.cut1 R h = 0
    funext e
    change h e.val = 0
    have outside : e.val ∉ L.candidates := fun he => L.outside e.val he e.property
    simp only [h, dif_neg outside]
  refine ⟨⟨h, fixed, fun e he => (he (Set.mem_univ e)).elim⟩, ?_⟩
  funext e
  change h e.val.val = f e
  simp only [h, dif_pos e.val.property, dif_neg e.property]

/-- The kernel consists exactly of the full cochains from the smaller scope. -/
theorem restrictFrozen_zero (h : L.C1 R Set.univ) :
    restrictFrozen L S R h = 0 ↔ h ∈ allowed L R (Set.subset_univ S) := by
  rw [mem_allowed]
  constructor
  · intro e
    exact ⟨h.property.1, fun x hx => congrFun e ⟨x, hx⟩⟩
  · intro e
    exact funext fun x => e.2 x.val x.property

/-- The ambient quotient in Theorem 21.17 over the integers. -/
def frozenGroup (R : Selection p q X) :
    (L.C1 R Set.univ ⧸ (L.inc1 R (Set.subset_univ S)).toIntLinearMap.range) ≃ₗ[ℤ]
      Values L S R :=
  compare _ (restrictFrozen L S R).toIntLinearMap (Submodule.mkQ_surjective _)
    (restrictFrozen_onto L S R) fun x =>
      (Submodule.Quotient.mk_eq_zero _).trans (restrictFrozen_zero L S x).symm

variable (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- The allowed subspace U inside the full edge space V. -/
abbrev permission := (includeEdges L (R := R) (Set.subset_univ S) k).range

/-- Linear restriction to the frozen coordinates of (11.4). -/
def restrictLinear : edges L (R := R) k Set.univ →ₗ[k] Values L S R :=
  { restrictFrozen L S R with map_smul' := fun _ _ => rfl }

/-- The ambient quotient is precisely the frozen edge space. -/
def frozenField :
    (edges L (R := R) k Set.univ ⧸ permission L (R := R) S k) ≃ₗ[k] Values L S R :=
  compare _ (restrictLinear L (R := R) S k) (Submodule.mkQ_surjective _)
    (restrictFrozen_onto L S R) fun x =>
      (Submodule.Quotient.mk_eq_zero _).trans (restrictFrozen_zero L S x).symm

/-- Read the original coordinates of any representative of the linear quotient. -/
theorem frozenField_apply (x : edges L (R := R) k Set.univ) (e : Frozen L S) :
    frozenField L (R := R) S k ((permission L (R := R) S k).mkQ x) e = x.val e.val.val :=
  congrFun (compare_apply _ _ _ _ _ x) e

end SHIGURE.Ariadne.Conservation
