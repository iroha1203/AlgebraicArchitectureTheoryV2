import Formal.SHIGURE.Part1.NameOnlyModelReadout

/-! # Actual structure maps on complete named reducts

Construction 7.5 reads endpoint maps from actual mixed model maps. The
existing name interpretation and its whole reduct comparison provide this
restriction for arbitrary structures, including all partial-domain values.
Using the empty-Law ambient models requires no extra Law certificate.
-/

universe u

noncomputable section

namespace SHIGURE.SignatureNames

open CategoryTheory

variable {S T : Signature.{u}}

/-- Restrict every actual structure map along typed primitive names using the existing actual pullback functor. -/
def restrictStructureMap (n : SignatureNames S T) {A B : Structure T} (g : StructureMap A B) :
    StructureMap (n.restrict A) (n.restrict B) :=
  cast (congrArg₂ StructureMap
    (n.toInterpretation_pullback_obj_restrict A.emptyModel)
    (n.toInterpretation_pullback_obj_restrict B.emptyModel))
      (((n.toInterpretation (T := T.emptyTheory)).pullback.map
        (show A.emptyModel ⟶ B.emptyModel from InducedCategory.homMk g)).hom)

/-- Restriction API: every original component is exactly the ambient map at its named sort. -/
theorem restrictStructureMap_apply (n : SignatureNames S T) {A B : Structure T}
    (g : StructureMap A B) (s : S.SortType) (x : (n.restrict A).carrier s) :
    (n.restrictStructureMap g).onSort s x = g.onSort (n.onSort s) x := by
  rw [restrictStructureMap, StructureMap.cast_onSort
    (n.toInterpretation_pullback_obj_restrict A.emptyModel)
    (n.toInterpretation_pullback_obj_restrict B.emptyModel), Interpretation.pullback_map_apply]
  simp only [cast_eq]
  rfl

/-- Restriction API: the complete identity structure map remains the identity map. -/
theorem restrictStructureMap_id (n : SignatureNames S T) (A : Structure T) :
    n.restrictStructureMap (show StructureMap A A from 𝟙 A) =
      (show StructureMap (n.restrict A) (n.restrict A) from 𝟙 (n.restrict A)) := by
  apply StructureMap.ext
  intro s x
  rw [restrictStructureMap_apply]
  rfl

/-- Restriction API: all actual structure-map compositions are retained in their original order. -/
theorem restrictStructureMap_comp (n : SignatureNames S T) {A B C : Structure T}
    (g : StructureMap A B) (h : StructureMap B C) :
    n.restrictStructureMap (h.comp g) =
      (n.restrictStructureMap h).comp (n.restrictStructureMap g) := by
  apply StructureMap.ext
  intro s x
  change (n.restrictStructureMap (h.comp g)).onSort s x =
    (n.restrictStructureMap h).onSort s ((n.restrictStructureMap g).onSort s x)
  simp only [restrictStructureMap_apply]
  rfl

end SHIGURE.SignatureNames
