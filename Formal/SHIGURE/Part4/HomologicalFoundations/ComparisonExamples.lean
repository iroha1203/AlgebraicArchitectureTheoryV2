import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonNatural
import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveExamples

/-!
# Naturality for two lifts that differ on the chain level (C.1)

Over the integers, evaluation at zero is different from the identity
before localization. Both lifts act identically on the comparison from
the canonical truncation.
-/

namespace SHIGURE.Cotangent
open CategoryTheory
universe w

/-- A concrete presentation change preserves the comparison, even
though its chain map is different from the identity. -/
theorem integer_collapse [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    Conormal.map (Conormal.collapse ℤ).toExtensionHom ≠ 𝟙 _ ∧
      (presentationIso (CommAlgCat.of ℤ ℤ) (Conormal.point ℤ)).hom ≫
        Conormal.derivedMap (Conormal.collapse ℤ).toExtensionHom =
      (presentationIso (CommAlgCat.of ℤ ℤ) (Conormal.point ℤ)).hom :=
  ⟨Conormal.collapse_ne ℤ, presentationIso_natural (CommAlgCat.of ℤ ℤ)
    (Conormal.point ℤ) (Conormal.point ℤ) (Conormal.collapse ℤ).toExtensionHom⟩

end SHIGURE.Cotangent
