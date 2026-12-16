import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportTest

/-! # Declaration descent for sheaf models of positive Laws in Theorem 10.3

A single Law can be compared on any patch containing its support. The joint
support hypothesis of Setting 10.1 supplies such a patch separately for each
Law, so the global criterion tests every member of the given family.
-/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Copying DeclFields SheafDecl SheafBridge

universe u v
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (B : Scheme.{u}) {J : Type v} (L : J → Written P) (K : DeclarationCover U)

/-- For Theorem 10.3, the identification of any reconstruction with the
datum compares the same positive Law on each patch carrying its references. -/
theorem holdsLaw_iff_of_iso (A : LocalData B U)
    (D : Inclusion.Data (presheaf (rules B P)) K.piece)
    (e : (comparison (rules B P) K).obj A ≅ D) (i : K.Index) (j : J)
    (h : DeclarationContext.closure (L j).refs ≤ K.piece i) :
    (realize ((res (rules B P) (h.trans (show K.piece i ≤ U from K.subset i))).obj A)).holdsLaw
        (L j).statement ↔
      (realize ((res (rules B P) h).obj (D.obj i))).holdsLaw (L j).statement :=
  DeclFields.test_iff_of_iso (fun j => condition B (L j)) K A D e i j h

/-- Under Setting 10.1 no Law is omitted from the global test. Theorem 10.3
therefore detects all Laws from the original patch data for any identified model. -/
theorem all_iff_of_iso (joint : SupportCover.Together K (fun j => (L j).refs))
    (A : LocalData B U) (D : Inclusion.Data (presheaf (rules B P)) K.piece)
    (e : (comparison (rules B P) K).obj A ≅ D) :
    (∀ j, (realize ((res (rules B P)
        (DeclarationContext.closure_le_iff.mpr (SupportCover.Together.ambient K joint j))).obj A)).holdsLaw
          (L j).statement) ↔
      acceptsLocally (fun j => condition B (L j)) K D := by
  refine Iff.trans ?_ (DeclFields.accepts_iff_of_iso (fun j => condition B (L j)) K joint A D e)
  exact ⟨fun a j _ => a j, fun a j =>
    a j (DeclarationContext.closure_le_iff.mpr (SupportCover.Together.ambient K joint j))⟩

/-- Theorem 10.3 for the actual reconstruction of arbitrary primitive data.
Setting 10.1 suffices even when the given patches fail some of the Laws. -/
theorem global_iff (joint : SupportCover.Together K (fun j => (L j).refs))
    (D : Inclusion.Data (presheaf (rules B P)) K.piece) :
    accepts (fun j => condition B (L j)) U
        (global (rules B P) K D (SheafDecl.transport B P)) ↔
      acceptsLocally (fun j => condition B (L j)) K D :=
  DeclFields.global_iff (fun j => condition B (L j)) K (SheafDecl.transport B P) D joint

/-- Theorem 10.3 for the full categories of sheaf models satisfying the
Laws of Setting 10.1, using the primitive transport on sheaves and subsheaves. -/
theorem checkedComparison_isEquivalence
    (joint : SupportCover.Together K (fun j => (L j).refs)) :
    (DeclFields.checkedComparison (fun j => condition B (L j)) K joint).IsEquivalence :=
  DeclFields.checkedEquivalence (fun j => condition B (L j)) K joint (SheafDecl.transport B P)

end SHIGURE.SheafSupport
