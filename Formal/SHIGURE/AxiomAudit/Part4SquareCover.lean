import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareControl
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareCoordinate
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareCover
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareData
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareDelta
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareEdges
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareGlobal
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareLabel
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareMeet
import Formal.SHIGURE.Part4.DeformationsObstructions.SquarePairs
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareSlots
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareTriple
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareVertices

/-! # Kernel audit for the directed four-cycle and its actual Cech cochains -/

namespace SHIGURE.AxiomAudit.Part4SquareCover

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Rotation.Square.identityFamily,
  SHIGURE.Rotation.Square.two_positions,
  SHIGURE.Rotation.Square.coeff,
  SHIGURE.Rotation.Square.coord,
  SHIGURE.Rotation.Square.put,
  SHIGURE.Rotation.Square.coord_put,
  SHIGURE.Rotation.Square.coord_res,
  SHIGURE.Rotation.Square.eq_empty,
  SHIGURE.Rotation.Square.tree,
  SHIGURE.Rotation.Square.cover,
  SHIGURE.Rotation.Square.graph,
  SHIGURE.Rotation.Square.U,
  SHIGURE.Rotation.Square.vertex_iff,
  SHIGURE.Rotation.Square.edge_iff,
  SHIGURE.Rotation.Square.closed,
  SHIGURE.Rotation.Square.covers,
  SHIGURE.Rotation.Square.different,
  SHIGURE.Rotation.Square.face_coord,
  SHIGURE.Rotation.Square.edge_delta,
  SHIGURE.Rotation.Square.four_differences,
  SHIGURE.Rotation.Square.edges,
  SHIGURE.Rotation.Square.edges_apply,
  SHIGURE.Rotation.Square.two_zero,
  SHIGURE.Rotation.Square.closed_cochain,
  SHIGURE.Rotation.Square.atVertex,
  SHIGURE.Rotation.Square.along,
  SHIGURE.Rotation.Square.unchanged,
  SHIGURE.Rotation.Square.around,
  SHIGURE.Rotation.Square.impossible,
  SHIGURE.Rotation.Square.label,
  SHIGURE.Rotation.Square.number,
  SHIGURE.Rotation.Square.source,
  SHIGURE.Rotation.Square.target,
  SHIGURE.Rotation.Square.localLift,
  SHIGURE.Rotation.Square.localState,
  SHIGURE.Rotation.Square.comparison,
  SHIGURE.Rotation.Square.mem_pair,
  SHIGURE.Rotation.Square.no_edge,
  SHIGURE.Rotation.Square.singleton,
  SHIGURE.Rotation.Square.meet01,
  SHIGURE.Rotation.Square.meet12,
  SHIGURE.Rotation.Square.meet23,
  SHIGURE.Rotation.Square.meet03,
  SHIGURE.Rotation.Square.empty02,
  SHIGURE.Rotation.Square.empty13,
  SHIGURE.Rotation.Square.p01,
  SHIGURE.Rotation.Square.p02,
  SHIGURE.Rotation.Square.p03,
  SHIGURE.Rotation.Square.p12,
  SHIGURE.Rotation.Square.p13,
  SHIGURE.Rotation.Square.p23,
  SHIGURE.Rotation.Square.pair_ext,
  SHIGURE.Rotation.Square.all_pairs,
  SHIGURE.Rotation.Square.position,
  SHIGURE.Rotation.Square.slot,
  SHIGURE.Rotation.Square.slot_position,
  SHIGURE.Rotation.Square.listed,
  SHIGURE.Rotation.Square.at_end,
  SHIGURE.Rotation.Square.shared,
  SHIGURE.Rotation.Square.closing,
  SHIGURE.Rotation.Square.diagonal,
  SHIGURE.Rotation.Square.triple_empty,
  SHIGURE.Rotation.Square.start,
  SHIGURE.Rotation.Square.vertices,
  SHIGURE.Rotation.Square.vertices_apply
]

end SHIGURE.AxiomAudit.Part4SquareCover

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SquareCover
