import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportRestriction
import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportPrimitive

/-! # Effective declaration descent with all supported tensor Laws -/

noncomputable section
namespace SHIGURE.TensorSupport
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext DeclarationContext.Selected DeclFields TensorDecl TensorBridge

universe u v
variable {P : PrimitivePresentation.{u}} {U V W : DeclarationContext P} {S : Scheme.{u}}
  {k : Type u} [CommRing k]

variable {J : Type v} (b : S ⟶ Spec (CommRingCat.of k)) (L : J → Written k P)
  (K : DeclarationCover U)

/-- Read all the supported tensor Laws on actual reducts of the coefficient model. -/
def satisfies (U : DeclarationContext P) : ObjectProperty (Whole S U) :=
  fun X => ∀ j (h : closure (L j).refs ≤ U),
    DomainLaws.laws (L j).equations (L j).clauses b (reduct h X)

/-- The supported tests on fields are exactly the Laws of the indicated reducts. -/
theorem satisfies_iff (X : Whole S U) :
    satisfies b L U X ↔ accepts (fun j => condition b (L j)) U (decompose X) := Iff.rfl

/-- Restriction preserves every Law whose references survive. -/
theorem satisfies_reduct (a : V ≤ U) {X : Whole S U} (hX : satisfies b L U X) :
    satisfies b L V (reduct a X) := by
  rw [satisfies_iff, decompose_reduct]
  exact fun j h => hX j (h.trans a)

/-- For a specified descent identification, compare a Law on the original
reduct and on any chart containing its support. -/
theorem chart_iff (X : Whole S U) (D : Inclusion.Data (presheaf (rules S P)) K.piece)
    (e : (fromWhole S K).obj X ≅ D) (i : K.Index) (j : J)
    (h : closure (L j).refs ≤ K.piece i) :
    DomainLaws.laws (L j).equations (L j).clauses b
        (reduct (h.trans (show K.piece i ≤ U from K.subset i)) X) ↔
      DomainLaws.laws (L j).equations (L j).clauses b
        (realize ((res (rules S P) h).obj (D.obj i))) :=
  test_iff_of_iso (fun j => condition b (L j)) K (decompose X) D e i j h

variable (joint : SupportCover.Together K (fun j => (L j).refs))

/-- Simultaneous detection of equations and inclusions on the declaration cover. -/
theorem local_iff (joint : SupportCover.Together K (fun j => (L j).refs)) (X : Whole S U) :
    satisfies b L U X ↔
      acceptsLocally (fun j => condition b (L j)) K ((fromWhole S K).obj X) :=
  accepts_iff (fun j => condition b (L j)) K joint (decompose X)

/-- Local detection for arbitrary choices of glued representative. -/
theorem global_iff (joint : SupportCover.Together K (fun j => (L j).refs))
    (X : Whole S U) (D : Inclusion.Data (presheaf (rules S P)) K.piece)
    (e : (fromWhole S K).obj X ≅ D) :
    satisfies b L U X ↔ acceptsLocally (fun j => condition b (L j)) K D :=
  accepts_iff_of_iso (fun j => condition b (L j)) K joint (decompose X) D e

/-- The declaration comparison on models satisfying the supported Laws. -/
def comparison (joint : SupportCover.Together K (fun j => (L j).refs)) :
    (satisfies b L U).FullSubcategory ⥤
      (acceptsLocally (fun j => condition b (L j)) K).FullSubcategory :=
  TensorLaws.restrict (fromWhole S K) _ _ (local_iff b L K joint)

/-- Structure maps keep their original linear maps, with no invertibility condition. -/
theorem comparison_map {X Y : (satisfies b L U).FullSubcategory} (f : X ⟶ Y)
    (i : K.Index) (s : SortName (K.piece i)) :
    ((((comparison b L K joint).map f).hom.app i).app s.val s.property).hom =
      f.hom.hom.hom.onSort (Sum.inl (SheafBridge.includeSort (K.subset i) s)) :=
  fromWhole_map K f.hom i s

/-- Theorem 10.3 for tensor equations and inclusions with the joint
reference condition of Setting 10.1. -/
theorem isEquivalence : (comparison b L K joint).IsEquivalence := by
  letI := fromWhole_isEquivalence S K
  exact TensorLaws.restrict_isEquivalence (fromWhole S K) _ _ (local_iff b L K joint)
    (locally_of_iso _ K)

end SHIGURE.TensorSupport
