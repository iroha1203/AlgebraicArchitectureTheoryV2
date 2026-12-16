import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ShapeData
import Formal.SHIGURE.Part4.Ariadne.ShapeDiagram
import Formal.SHIGURE.Part4.Ariadne.ShapeExample
import Formal.SHIGURE.Part4.Ariadne.ShapeNaturality
import Formal.SHIGURE.Part4.Ariadne.ShapeRead
import Formal.SHIGURE.Part4.Ariadne.ShapeRecovery
import Formal.SHIGURE.Part4.Ariadne.ShapeUnique

/-! # Kernel audit for the presented category of Proposition 11.5a -/

namespace SHIGURE.AxiomAudit.Part4Shape

/-- The Section 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Shape.Node,
  SHIGURE.Ariadne.Shape.Letter,
  SHIGURE.Ariadne.Shape.quiver,
  SHIGURE.Ariadne.Shape.node,
  SHIGURE.Ariadne.Shape.letter,
  SHIGURE.Ariadne.Shape.edges,
  SHIGURE.Ariadne.Shape.Rel,
  SHIGURE.Ariadne.Shape.J,
  SHIGURE.Ariadne.Shape.project,
  SHIGURE.Ariadne.Shape.vertex,
  SHIGURE.Ariadne.Shape.Diagram,
  SHIGURE.Ariadne.Shape.Diagram.value,
  SHIGURE.Ariadne.Shape.Diagram.assign,
  SHIGURE.Ariadne.Shape.Diagram.free,
  SHIGURE.Ariadne.Shape.Diagram.free_letter,
  SHIGURE.Ariadne.Shape.Diagram.free_path,
  SHIGURE.Ariadne.Shape.Diagram.sound,
  SHIGURE.Ariadne.Shape.Diagram.extend,
  SHIGURE.Ariadne.ReferenceExample.repairedDiagram,
  SHIGURE.Ariadne.ReferenceExample.repaired_comparison,
  SHIGURE.Ariadne.ReferenceExample.original_diagram_iff,
  SHIGURE.Ariadne.ReferenceExample.empty_not_generator,
  SHIGURE.Ariadne.Shape.natTransOfGenerators,
  SHIGURE.Ariadne.Shape.natTransOfGenerators_app,
  SHIGURE.Ariadne.Shape.naturality_iff,
  SHIGURE.Ariadne.Shape.natTrans_ext,
  SHIGURE.Ariadne.Shape.comparison,
  SHIGURE.Ariadne.Shape.edge,
  SHIGURE.Ariadne.Shape.map_path,
  SHIGURE.Ariadne.Shape.face,
  SHIGURE.Ariadne.Shape.read,
  SHIGURE.Ariadne.Shape.Diagram.extend_vertex,
  SHIGURE.Ariadne.Shape.Diagram.extend_letter,
  SHIGURE.Ariadne.Shape.Diagram.extend_edge,
  SHIGURE.Ariadne.Shape.Diagram.extend_comparison,
  SHIGURE.Ariadne.Shape.Diagram.ext,
  SHIGURE.Ariadne.Shape.Diagram.read_extend,
  SHIGURE.Ariadne.Shape.extend_read,
  SHIGURE.Ariadne.Shape.diagramEquiv,
  SHIGURE.Ariadne.Shape.functor_ext
]

end SHIGURE.AxiomAudit.Part4Shape

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Shape
