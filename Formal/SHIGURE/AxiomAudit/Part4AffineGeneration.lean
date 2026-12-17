import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.AffineGenerationCharts
import Formal.SHIGURE.Part4.Ariadne.AffineGenerationExample
import Formal.SHIGURE.Part4.Ariadne.AffineGenerationFinite
import Formal.SHIGURE.Part4.Ariadne.AffineGenerationGluing
import Formal.SHIGURE.Part4.Ariadne.AffineGenerationMembers
import Formal.SHIGURE.Part4.Ariadne.AffineGenerationTables
import Formal.SHIGURE.Part4.Ariadne.AffineGenerationTests

/-! # Kernel audit for gluing and finite tables in Theorem 11.13 -/

namespace SHIGURE.AxiomAudit.Part4AffineGeneration

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.AffineTower.chartRows,
  SHIGURE.Ariadne.AffineTower.chart_operation,
  SHIGURE.Ariadne.AffineTower.chartMoves,
  SHIGURE.Ariadne.AffineTower.Sample.rows_empty,
  SHIGURE.Ariadne.AffineTower.Sample.hits_empty,
  SHIGURE.Ariadne.AffineTower.rowList,
  SHIGURE.Ariadne.AffineTower.moveList,
  SHIGURE.Ariadne.AffineTower.glue_rows,
  SHIGURE.Ariadne.AffineTower.row_essential,
  SHIGURE.Ariadne.AffineTower.overlapMoves,
  SHIGURE.Ariadne.AffineTower.atlas,
  SHIGURE.Ariadne.AffineTower.atlas_external,
  SHIGURE.Ariadne.AffineTower.generatedRows,
  SHIGURE.Ariadne.AffineTower.generatedMoves,
  SHIGURE.Ariadne.AffineTower.tableRepairs,
  SHIGURE.Ariadne.AffineTower.tableArrows,
  SHIGURE.Ariadne.AffineTower.table_lists,
  SHIGURE.Ariadne.AffineTower.rows_obstruction,
  SHIGURE.Ariadne.AffineTower.rows_transversal,
  SHIGURE.Ariadne.AffineTower.rows_minimal
]

end SHIGURE.AxiomAudit.Part4AffineGeneration

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4AffineGeneration
