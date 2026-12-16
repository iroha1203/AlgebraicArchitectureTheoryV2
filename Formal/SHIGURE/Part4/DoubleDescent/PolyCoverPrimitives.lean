import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverGluing
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialCarrierTransport
import Formal.SHIGURE.Part2.Marked.MarkedRealizations

/-!
# Recovering the bounded primitives and the original frames of Theorem 10.3

## Implementation notes

Read the coefficient sections of Proposition 7.9 at the bounds of Setting 10.1.
The linear identifications used for the primitive squares also carry each
chosen frame back to the corresponding restriction of the global model.
A frame is an optional input on one chart. Requiring a frame on the base
would restrict the descended carriers to globally free sheaves.
-/

noncomputable section
namespace SHIGURE.PolyCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeDescent PolynomialRealizations RealizationFamilies
universe u v
variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : Data E rank d cover)

local notation "G" => global E rank d cover D

/-- Theorem 10.3 recovers the prescribed sort ranks and hence the ranks
of the full input modules, counting every occurrence in the typed list. -/
theorem global_rank :
    (∀ s, IsFiniteLocallyFreeOfRank ((G).str.carrier s) (rank s)) ∧
    ∀ Γ : List sig.SortType, IsFiniteLocallyFreeOfRank
      (polynomialInputModule (G).str.carrier Γ) (∑ v : (Σ s, Var Γ s), rank v.1) :=
  ⟨(G).carrierRank, fun Γ => polynomialInputModule_rank (G).str.carrier Γ rank (G).carrierRank⟩

/-- Proposition 7.9 determines a unique coefficient section from the
operation itself, with no choice of coordinates on the base. -/
private theorem unique_coefficient {P Q : X.Modules} (hp : IsFiniteLocallyFreeModule P)
    (hq : IsFiniteLocallyFreeModule Q) {n : ℕ} (a : SheafNaturalMap P Q)
    (ha : HasSheafDegreeLE P Q n a) :
    ∃! c : unitModule X ⟶ symmetricCoefficientSheaf P Q n,
      (polynomialOperationCoefficientEquiv P Q hp hq n c).val = a := by
  let e := polynomialOperationCoefficientEquiv P Q hp hq n
  refine ⟨e.symm ⟨a, ha⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩), ?_⟩
  intro c hc
  apply e.injective
  rw [e.apply_symm_apply]
  exact Subtype.ext hc

/-- For a total symbol of Setting 10.1 the global bound yields a unique
section of the symmetric coefficient sheaf at that very degree. -/
theorem global_total (f : sig.Total) :
    HasSheafDegreeLE _ _ (d.total f) ((G).str.total f) ∧
    ∃! c : unitModule X ⟶ symmetricCoefficientSheaf
      (polynomialInputModule (G).str.carrier (sig.totalArity f).inputs)
      ((G).str.carrier (sig.totalArity f).output) (d.total f),
      (polynomialOperationCoefficientEquiv _ _
        ((global_rank E rank d cover D).2 (sig.totalArity f).inputs).1
        ((G).carrierRank (sig.totalArity f).output).1 (d.total f) c).val = (G).str.total f :=
  ⟨(G).bounded.1 f, unique_coefficient
    ((global_rank E rank d cover D).2 (sig.totalArity f).inputs).1
    ((G).carrierRank (sig.totalArity f).output).1 _ ((G).bounded.1 f)⟩

/-- The same recovery uses the separate bound and declared output
of each quantity of Setting 10.1. -/
theorem global_quantity (q : sig.Quantity) :
    HasSheafDegreeLE _ _ (d.quantity q) ((G).str.quantity q) ∧
    ∃! c : unitModule X ⟶ symmetricCoefficientSheaf
      (polynomialInputModule (G).str.carrier (sig.quantityArity q).inputs)
      ((G).str.carrier (sig.quantityArity q).output) (d.quantity q),
      (polynomialOperationCoefficientEquiv _ _
        ((global_rank E rank d cover D).2 (sig.quantityArity q).inputs).1
        ((G).carrierRank (sig.quantityArity q).output).1 (d.quantity q) c).val = (G).str.quantity q :=
  ⟨(G).bounded.2 q, unique_coefficient
    ((global_rank E rank d cover D).2 (sig.quantityArity q).inputs).1
    ((G).carrierRank (sig.quantityArity q).output).1 _ ((G).bounded.2 q)⟩

variable (i : cover.I₀)

/-- Evaluate the effective descent isomorphism of Theorem 10.3 at the
given member of the original cover, retaining both linear arrows. -/
def chartIso : (G).pullback (cover.f i) ≅ D.obj i :=
  (CoeffPairs.extend (models E rank d) cover.f ⋙
    descentEvaluation (models E rank d) cover.f i).mapIso (effective E rank d cover D)

/-- The local identification of Theorem 10.3 intertwines the pulled
total operation with its original interpretation on all tests. -/
theorem effective_total (f : sig.Total) :
    (((G).pullback (cover.f i)).str.total f).comp (SheafNaturalMap.ofModuleHom
      (((effective E rank d cover D).hom.hom.hom i).onSort (sig.totalArity f).output)) =
    (SheafNaturalMap.ofModuleHom (polynomialInputModuleMap
      ((effective E rank d cover D).hom.hom.hom i).onSort (sig.totalArity f).inputs)).comp
        ((D.obj i).str.total f) :=
  (chartIso E rank d cover D i).hom.total_naturalMap_square f

/-- For a quantity the same effective descent maps act on every typed
input and on the quantity's own output sort. -/
theorem effective_quantity (q : sig.Quantity) :
    (((G).pullback (cover.f i)).str.quantity q).comp (SheafNaturalMap.ofModuleHom
      (((effective E rank d cover D).hom.hom.hom i).onSort (sig.quantityArity q).output)) =
    (SheafNaturalMap.ofModuleHom (polynomialInputModuleMap
      ((effective E rank d cover D).hom.hom.hom i).onSort (sig.quantityArity q).inputs)).comp
        ((D.obj i).str.quantity q) :=
  (chartIso E rank d cover D i).hom.quantity_naturalMap_square q

variable (frame : ∀ s, Marked.freeModuleSheaf (cover.X i) (rank s) ≅ (D.obj i).str.carrier s)

/-- Transport a given chart frame to the restriction of the unframed
global model via the inverse of its actual descent identification. -/
def pulledFrame (s : sig.SortType) :
    Marked.freeModuleSheaf (cover.X i) (rank s) ≅ ((G).pullback (cover.f i)).str.carrier s :=
  frame s ≪≫ ((sheafPolynomialCarrier (X := cover.X i) (T := equationTheory E) (n := rank) (d := d) s).mapIso (chartIso E rank d cover D i)).symm

/-- Transporting the supplied chart's primitives into free coordinates
gives a model isomorphic to the restriction of the global model. -/
def frameIso :
    SheafPolynomialModel.transport (D.obj i) (fun s => Marked.freeModuleSheaf (cover.X i) (rank s))
      (fun s => (frame s).symm) ≅ (G).pullback (cover.f i) :=
  (SheafPolynomialModel.transportIso (D.obj i) _ (fun s => (frame s).symm)).symm ≪≫
    (chartIso E rank d cover D i).symm

/-- The isomorphism of polynomial models realizes the transported frame
on every sort, including rank zero. -/
theorem frameIso_onSort (s : sig.SortType) :
    (frameIso E rank d cover D i frame).hom.onSort s =
      (pulledFrame E rank d cover D i frame s).hom := rfl

/-- Identifying the restriction with the original chart recovers exactly
the specified frame, with no compatibility assumption on other frames. -/
theorem frameIso_recovers (s : sig.SortType) :
    (frameIso E rank d cover D i frame).hom.onSort s ≫
      ((effective E rank d cover D).hom.hom.hom i).onSort s = (frame s).hom := by
  let e := (sheafPolynomialCarrier (X := cover.X i) (T := equationTheory E) (n := rank) (d := d) s).mapIso (chartIso E rank d cover D i)
  change ((frame s).hom ≫ e.inv) ≫ e.hom = (frame s).hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end SHIGURE.PolyCover
