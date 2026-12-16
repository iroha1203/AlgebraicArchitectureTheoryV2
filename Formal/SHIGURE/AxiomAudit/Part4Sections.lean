import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SectionsData
import Formal.SHIGURE.Part4.Ariadne.SectionsExact
import Formal.SHIGURE.Part4.Ariadne.SectionsExample
import Formal.SHIGURE.Part4.Ariadne.SectionsExtension
import Formal.SHIGURE.Part4.Ariadne.SectionsFamily
import Formal.SHIGURE.Part4.Ariadne.SectionsPair
import Formal.SHIGURE.Part4.Ariadne.SectionsTest

/-! # Kernel audit for relative cochains in Theorem 11.6 -/

namespace SHIGURE.AxiomAudit.Part4Sections

/-- The Section 11.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Piece.Global,
  SHIGURE.Ariadne.Piece.Relative,
  SHIGURE.Ariadne.Piece.mem_relative,
  SHIGURE.Ariadne.Piece.project,
  SHIGURE.Ariadne.Piece.restrict,
  SHIGURE.Ariadne.Piece.restrict_project,
  SHIGURE.Ariadne.Piece.restrict_trans,
  SHIGURE.Ariadne.Piece.difference_lift,
  SHIGURE.Ariadne.Piece.short_exact,
  SHIGURE.Ariadne.ReferenceExample.fibers,
  SHIGURE.Ariadne.ReferenceExample.onFace,
  SHIGURE.Ariadne.ReferenceExample.onFace_equation,
  SHIGURE.Ariadne.ReferenceExample.not_relative,
  SHIGURE.Ariadne.Piece.inflate,
  SHIGURE.Ariadne.Piece.inflate_mem,
  SHIGURE.Ariadne.Piece.inflate_out,
  SHIGURE.Ariadne.Piece.project_inflate,
  SHIGURE.Ariadne.Piece.project_surjective,
  SHIGURE.Ariadne.Piece.mem_relative_of_res,
  SHIGURE.Ariadne.Piece.prolong,
  SHIGURE.Ariadne.Piece.prolong_mem,
  SHIGURE.Ariadne.Piece.prolong_out,
  SHIGURE.Ariadne.Piece.restrict_prolong,
  SHIGURE.Ariadne.Piece.restrict_surjective,
  SHIGURE.Ariadne.Piece.eq_of_project_eq,
  SHIGURE.Ariadne.Piece.existsUnique_project_eq,
  SHIGURE.Ariadne.Piece.pair,
  SHIGURE.Ariadne.Piece.difference,
  SHIGURE.Ariadne.Piece.pair_injective,
  SHIGURE.Ariadne.Piece.pair_exact,
  SHIGURE.Ariadne.ReferenceExample.onFace_ne,
  SHIGURE.Ariadne.ReferenceExample.compatible_pair,
  SHIGURE.Ariadne.ReferenceExample.incompatible_pair
]

end SHIGURE.AxiomAudit.Part4Sections

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Sections
