import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportRestriction
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportModels
import Formal.SHIGURE.Part4.DoubleDescent.SheafLawsFormula

/-! # Law and formula comparison between actual Chapter 4 interpretations -/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields SheafDecl SheafBridge

universe u v
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {B : Scheme.{u}}

variable (K : DeclarationCover U) (A : LocalData B U)
  (D : Inclusion.Data (presheaf (rules B P)) K.piece)
  (e : (comparison (rules B P) K).obj A ≅ D) (i : K.Index)

/-- Use the given descent identification in the Chapter 4 category. -/
def chartIso : realize ((res (rules B P) (K.subset i)).obj A) ≅ realize (D.obj i) :=
  (interpretation B (K.piece i)).mapIso ((Inclusion.Data.project i).mapIso e)

/-- Theorem 10.3 compares the actual assignments over the very same test scheme.
The input tuple follows the chosen chart identification. -/
theorem formula_chart {Γ : List (SortName (K.piece i))}
    (p : Formula (signature (K.piece i)) Γ) (T : Over B)
    (x : (sheafTuple (slots (cut (K.subset i) A.carrier)) Γ).val.obj (op T)) :
    (sheafTupleMap (chartIso K A D e i).hom.onSort Γ).val.app (op T) x ∈
        ((realize (D.obj i)).interpretFormula p).carrier.obj (op T) ↔
      (renameTuple (includeSort (K.subset i)) (slots A.carrier) Γ).val.app (op T) x ∈
        ((realize A).interpretFormula ((inclusion (K.subset i)).formula p)).carrier.obj (op T) :=
  (SheafLaws.formula_iso (chartIso K A D e i) p T x).trans (formula_iff (K.subset i) A p (op T) x)

include e in
/-- Compare the same supported Law read in the whole vocabulary and on one chart. -/
theorem law_chart (w : Written P) (h : DeclarationContext.closure w.refs ≤ K.piece i) :
    (realize A).holdsLaw (w.atContext (h.trans (show K.piece i ≤ U from K.subset i))) ↔
      (realize (D.obj i)).holdsLaw (w.atContext h) :=
  (holdsLaw_iff _ A w.statement).symm.trans
    ((holdsLaw_iff_of_iso B (fun _ : Unit => w) K A D e i () h).trans
      (holdsLaw_iff h (D.obj i) w.statement))

/-- The full family of Laws, read directly on each Chapter 4 structure. -/
def satisfies {J : Type v} (L : J → Written P) (X : Whole B U) : Prop :=
  ∀ j (h : DeclarationContext.closure (L j).refs ≤ U), X.holdsLaw ((L j).atContext h)

/-- The declaration test implements the written semantics of every retained Law. -/
theorem satisfies_iff {J : Type v} (L : J → Written P) :
    satisfies L (realize A) ↔ accepts (fun j => condition B (L j)) U A :=
  ⟨fun a j h => (holdsLaw_iff h A (L j).statement).mpr (a j h),
    fun a j h => (holdsLaw_iff h A (L j).statement).mp (a j h)⟩

include e in
/-- Simultaneous preservation and reflection on any identified reconstruction. -/
theorem all_chart {J : Type v} (L : J → Written P)
    (joint : SupportCover.Together K (fun j => (L j).refs)) :
    satisfies L (realize A) ↔ ∀ i, satisfies L (realize (D.obj i)) :=
  (satisfies_iff A L).trans
    ((DeclFields.accepts_iff_of_iso (fun j => condition B (L j)) K joint A D e).trans
      (forall_congr' fun i => (satisfies_iff (D.obj i) L).symm))

end SHIGURE.SheafSupport
