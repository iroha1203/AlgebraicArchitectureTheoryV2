import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectMatching
import Formal.SHIGURE.Part4.DoubleDescent.NativeDescentMaps
import Formal.SHIGURE.Part4.DoubleDescent.InclusionIso

/-! # Effective native descent with all structure maps (Theorem 10.3) -/

noncomputable section
namespace SHIGURE.Inclusion.Native
open CategoryTheory DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (cover : DeclarationCover U)
  (A : Data (modelPresheaf P) cover.piece)

/-- The recovered local identifications commute with the prescribed isomorphism
on each common subcontext. -/
theorem local_square (i j : cover.Index) {W : DeclarationContext P}
    (a : W ≤ cover.piece i) (b : W ≤ cover.piece j) :
    (((comparison cover).obj (global cover A)).iso i j a b).hom ≫
        (DeclarationContext.res a).map (localIso cover A i).hom =
      (DeclarationContext.res b).map (localIso cover A j).hom ≫ (A.iso i j a b).hom := by
  change eqToHom (((global cover A).restrict_comp (cover.subset j) b).trans
    ((global cover A).restrict_comp (cover.subset i) a).symm) ≫ _ = _
  simp only [localIso, Iso.trans_hom, eqToIso.hom, Functor.map_comp, eqToHom_map,
    Category.assoc, aligned_square, eqToHom_trans_assoc]

/-- The global native model realizes the specified descent datum up to
an isomorphism which recovers every chosen carrier identification. -/
def effective : (comparison cover).obj (global cover A) ≅ A :=
  Data.isoMk (localIso cover A) (local_square cover A)

/-- Essential surjectivity allows arbitrary cocycles of local isomorphisms. -/
instance comparisonEssSurj : (comparison cover).EssSurj where
  mem_essImage A := ⟨global cover A, ⟨effective cover A⟩⟩

/-- The restriction functor of Theorem 10.3 is an equivalence on the
native category, without passing to its core. -/
instance comparisonIsEquivalence : (comparison cover).IsEquivalence where

/-- The resulting equivalence has the original comparison as forward functor. -/
def equivalence : Models U ≌ Data (modelPresheaf P) cover.piece :=
  (comparison cover).asEquivalence

end SHIGURE.Inclusion.Native
