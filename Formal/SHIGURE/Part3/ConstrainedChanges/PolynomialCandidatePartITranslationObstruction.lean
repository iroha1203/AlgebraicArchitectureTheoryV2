import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartITranslation

/-! # A translated Law refutes an inadmissible fixed translation

The criterion uses target-model soundness. A primitive preservation
square, including its value on the image of the state map, is independent
of this test at an arbitrary target input.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations

variable {V : VertexSignatures} {k : Type u} [CommRing k]

/-- A countermodel to a translated required Law rules out the fixed Part I
interpretation of the precise polynomial replacement terms. This is tested
at any well-typed target assignment to the translated context. -/
theorem isEmpty_derivations_of_failed_law (L : Declarations V k) (g : Fin V.generatorCount)
    (charts : L.PartIChartTranslation g)
    (B : SHIGURE.Model (L.partILocalTheory (V.target g)))
    (n : (L.partILocalTheory (V.source g)).LawName)
    (e : Assignment B.obj.carrier
      (((L.partILocalTheory (V.source g)).law n).context.map (partISortMap g)))
    (h : ((L.partITranslation g charts).formula
      ((L.partILocalTheory (V.source g)).law n).input).Holds B.obj e)
    (failure : ¬ ((L.partITranslation g charts).formula
      ((L.partILocalTheory (V.source g)).law n).conclusion).Holds B.obj e) :
    IsEmpty (L.PartIInterpretationDerivations g charts) :=
  ⟨fun p => failure ((p.law n).sound B.obj B.property e h)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations
