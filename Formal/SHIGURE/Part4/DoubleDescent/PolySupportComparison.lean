import Formal.SHIGURE.Part4.DoubleDescent.PolySupportWritten
import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsRestriction

/-! # Declaration descent with the supported polynomial Laws of Theorem 10.3 -/

noncomputable section
namespace SHIGURE.PolySupport
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext DeclarationContext.Selected DeclFields PolyDecl PolyBridge

universe u v
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {r : P.signature.SortType → ℕ} {b : SheafPolynomialDegreeBounds P.signature}
  {k : Type u} [CommRing k]

variable (r b) {J : Type v} (c : k →+* Γ(S, ⊤)) (L : J → Written k P)
  (K : DeclarationCover U)

/-- Read all the supported polynomial Laws on actual reducts of the polynomial coefficient model. -/
def satisfies (U : DeclarationContext P) : ObjectProperty (Whole r b S U) :=
  fun X => ∀ j (h : closure (L j).refs ≤ U),
    Holds c (L j) (reduct h X)

/-- The supported tests on fields are exactly the Laws of the indicated reducts. -/
theorem satisfies_iff (X : Whole r b S U) :
    satisfies r b c L U X ↔ accepts (fun j => condition r b c (L j)) U (decompose X) := Iff.rfl

/-- Restriction preserves every Law whose references survive. -/
theorem satisfies_reduct (a : V ≤ U) {X : Whole r b S U} (hX : satisfies r b c L U X) :
    satisfies r b c L V (reduct a X) := by
  rw [satisfies_iff, decompose_reduct]
  exact fun j h => hX j (h.trans a)

/-- For a specified descent identification, compare a Law on the original
reduct and on any chart containing its support. -/
theorem chart_iff (X : Whole r b S U) (D : Inclusion.Data (presheaf (rules S P r b)) K.piece)
    (e : (fromWhole r b S K).obj X ≅ D) (i : K.Index) (j : J)
    (h : closure (L j).refs ≤ K.piece i) :
    Holds c (L j)
        (reduct (h.trans (show K.piece i ≤ U from K.subset i)) X) ↔
      Holds c (L j)
        (realize ((res (rules S P r b) h).obj (D.obj i))) :=
  test_iff_of_iso (fun j => condition r b c (L j)) K (decompose X) D e i j h

variable (joint : SupportCover.Together K (fun j => (L j).refs))

/-- Simultaneous detection of typed and scalar equations on the declaration cover. -/
theorem local_iff (joint : SupportCover.Together K (fun j => (L j).refs)) (X : Whole r b S U) :
    satisfies r b c L U X ↔
      acceptsLocally (fun j => condition r b c (L j)) K ((fromWhole r b S K).obj X) :=
  accepts_iff (fun j => condition r b c (L j)) K joint (decompose X)

/-- Local detection for arbitrary choices of glued representative. -/
theorem global_iff (joint : SupportCover.Together K (fun j => (L j).refs))
    (X : Whole r b S U) (D : Inclusion.Data (presheaf (rules S P r b)) K.piece)
    (e : (fromWhole r b S K).obj X ≅ D) :
    satisfies r b c L U X ↔ acceptsLocally (fun j => condition r b c (L j)) K D :=
  accepts_iff_of_iso (fun j => condition r b c (L j)) K joint (decompose X) D e

/-- The declaration comparison on models satisfying the supported Laws. -/
def comparison (joint : SupportCover.Together K (fun j => (L j).refs)) :
    (satisfies r b c L U).FullSubcategory ⥤
      (acceptsLocally (fun j => condition r b c (L j)) K).FullSubcategory :=
  TensorLaws.restrict (fromWhole r b S K) _ _ (local_iff r b c L K joint)

/-- Structure maps keep their original linear maps, with no invertibility condition. -/
theorem comparison_map {X Y : (satisfies r b c L U).FullSubcategory} (f : X ⟶ Y)
    (i : K.Index) (s : SortName (K.piece i)) :
    ((((comparison r b c L K joint).map f).hom.app i).app s.val s.property).hom =
      f.hom.onSort (SheafBridge.includeSort (K.subset i) s) :=
  fromWhole_map r b K f.hom i s

/-- Theorem 10.3 for typed and scalar equations with the joint
reference condition of Setting 10.1. -/
theorem isEquivalence : (comparison r b c L K joint).IsEquivalence := by
  letI := fromWhole_isEquivalence r b S K
  exact TensorLaws.restrict_isEquivalence (fromWhole r b S K) _ _ (local_iff r b c L K joint)
    (locally_of_iso _ K)

end SHIGURE.PolySupport
