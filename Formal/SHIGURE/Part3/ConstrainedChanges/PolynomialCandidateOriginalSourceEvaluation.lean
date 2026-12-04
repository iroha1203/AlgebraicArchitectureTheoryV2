import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceGeneratorRules
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceQuotient
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceCoefficientCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceRoundTrip

/-! # Candidate generation for the original named input

The fixed original input is a NamedSource with literal typed Laws and
primitive, parameter and authored-chart replacements. Fixed-coordinate
realization conditions are separately declared and contribute to the same
coefficient presentation. Native component names and their original Laws
are included in the local named theories.

GeneratorTerms.generated_evaluation gives the evaluation equivalence on
the whole input. Interpreted.actualIndexDiagram realizes each candidate
in the total category of named models. Interpreted.actualComparisonEquiv
compares the full original word maps. Interpreted.actualWordChi gives
coefficient coherence for those maps. Interpreted.actualWordModelHom_fromRoundTrip
uses the same candidate when a fixed coordinate round trip is written in
the coefficient display.
-/
