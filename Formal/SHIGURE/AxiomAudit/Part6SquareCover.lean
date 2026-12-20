import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Etale
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Examples
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Extent
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.FunctionField
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Generic
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Global
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Laurent
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Local
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Points
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Pullback
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Roots
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Section
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Square
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Surjective
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Units
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Valuation

/-! # Kernel audit for geometric solutions and regular sections of the square cover -/

namespace SHIGURE.AxiomAudit.Part6SquareCover

/-- Example 20.11. The square cover has no regular global section. -/
theorem check_section (k : Type) [Field k] :
    IsEmpty (Diagnostic.Numbering.Section (Query.Geometric.square k)) :=
  Query.Geometric.no_global k

#shigure_assert_standard_axioms_of [
  SHIGURE.Query.Geometric.derivative,
  SHIGURE.Query.Geometric.derivative_unit,
  SHIGURE.Query.Geometric.etale,
  SHIGURE.Query.Geometric.finite,
  SHIGURE.Query.Geometric.LocalAt,
  SHIGURE.Query.Geometric.etale_local,
  SHIGURE.Query.Geometric.zariski_local_impossible,
  SHIGURE.Query.Geometric.geometric_choices,
  SHIGURE.Query.Geometric.extent,
  SHIGURE.Query.Geometric.extent_nonneg,
  SHIGURE.Query.Geometric.extent_mul,
  SHIGURE.Query.Geometric.extent_zero_iff,
  SHIGURE.Query.Geometric.extent_unit,
  SHIGURE.Query.Geometric.toRational,
  SHIGURE.Query.Geometric.toRational_poly,
  SHIGURE.Query.Geometric.toRational_parameter,
  SHIGURE.Query.Geometric.toRational_injective,
  SHIGURE.Query.Geometric.rational_fraction_field,
  SHIGURE.Query.Geometric.generic,
  SHIGURE.Query.Geometric.generic_specializes,
  SHIGURE.Query.Geometric.generic_empty,
  SHIGURE.Query.Geometric.generic_range,
  SHIGURE.Query.Geometric.globalRoots,
  SHIGURE.Query.Geometric.isUnit_globalRoots,
  SHIGURE.Query.Geometric.no_global,
  SHIGURE.Query.Geometric.low,
  SHIGURE.Query.Geometric.high,
  SHIGURE.Query.Geometric.low_mem,
  SHIGURE.Query.Geometric.high_mem,
  SHIGURE.Query.Geometric.bounds,
  SHIGURE.Query.Geometric.product_mem,
  SHIGURE.Query.Geometric.low_mul,
  SHIGURE.Query.Geometric.high_mul,
  SHIGURE.Query.Geometric.generic_factors,
  SHIGURE.Query.Geometric.no_open_lift,
  SHIGURE.Query.Geometric.no_open_section,
  SHIGURE.Query.Geometric.no_local,
  SHIGURE.Query.Geometric.no_zariski_cover,
  SHIGURE.Query.Geometric.two_signs,
  SHIGURE.Query.Geometric.two_lifts,
  SHIGURE.Query.Geometric.two_points,
  SHIGURE.Query.Geometric.ramified,
  SHIGURE.Query.Geometric.cover,
  SHIGURE.Query.Geometric.diagonal,
  SHIGURE.Query.Geometric.diagonal_snd,
  SHIGURE.Query.Geometric.diagonal_coordinate,
  SHIGURE.Query.Geometric.diagonal_square,
  SHIGURE.Query.Geometric.roots,
  SHIGURE.Query.Geometric.roots_apply,
  SHIGURE.Query.Geometric.roots_unit,
  SHIGURE.Query.Geometric.lift_iff,
  SHIGURE.Query.Geometric.choices,
  SHIGURE.Query.Geometric.choices_diagonal,
  SHIGURE.Query.Geometric.negative,
  SHIGURE.Query.Geometric.choices_negative,
  SHIGURE.Query.Geometric.distinct_choices,
  SHIGURE.Query.Geometric.torus,
  SHIGURE.Query.Geometric.square,
  SHIGURE.Query.Geometric.punctured,
  SHIGURE.Query.Geometric.square_over,
  SHIGURE.Query.Geometric.square_parameter,
  SHIGURE.Query.Geometric.rootFiber,
  SHIGURE.Query.Geometric.geometric_lift,
  SHIGURE.Query.Geometric.lift_image,
  SHIGURE.Query.Geometric.surjective,
  SHIGURE.Query.Geometric.unit_iff,
  SHIGURE.Query.Geometric.unit_square_ne,
  SHIGURE.Query.Geometric.orderAtZero,
  SHIGURE.Query.Geometric.order_variable,
  SHIGURE.Query.Geometric.order_square,
  SHIGURE.Query.Geometric.no_rational_root
]

end SHIGURE.AxiomAudit.Part6SquareCover

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6SquareCover
