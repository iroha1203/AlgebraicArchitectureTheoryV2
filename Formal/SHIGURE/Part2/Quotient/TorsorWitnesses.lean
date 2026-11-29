import Formal.SHIGURE.Part2.Quotient.RegularQuotientCharts

/-! # Nonempty and empty tests for the original torsor data

The regular torsor gives a positive instance over every base. Empty total
spaces over a nonempty base cannot satisfy the original local-triviality
condition. Equivariant isomorphisms also retain actual scheme isomorphisms.
-/

namespace SHIGURE.StackGeometry
open AlgebraicGeometry CategoryTheory
noncomputable section
universe u

/-- The actual regular group action supplies a torsor over any test scheme. -/
theorem rightTorsor_nonempty {S T : Scheme.{u}} (G : Grp (Over S)) (b : T ⟶ S) :
    Nonempty (RightTorsor G (Over.mk b)) := ⟨regularRightTorsor G b⟩

/-- Empty total spaces over a nonempty test scheme are genuine negative torsor instances. -/
theorem not_exists_rightTorsor_empty_total {S : Scheme.{u}} (G : Grp (Over S))
    (T : Over S) [Nonempty T.left] :
    ¬ ∃ P : RightTorsor G T, IsEmpty P.total.left := by
  rintro ⟨P, h⟩
  obtain ⟨x, _⟩ := P.surjective_projection.surj (Classical.choice (inferInstance : Nonempty T.left))
  exact h.false x

/-- Empty and nonempty action schemes cannot be equivariantly isomorphic. -/
theorem not_equivariantIso_empty_nonempty {S : Scheme.{u}} {G : Grp (Over S)}
    {X Y : Over S} (a : RightSchemeAction G X) (b : RightSchemeAction G Y)
    [IsEmpty X.left] [Nonempty Y.left] : ¬ Nonempty (EquivariantIso a b) := by
  rintro ⟨e⟩
  exact isEmptyElim (e.iso.inv.left (Classical.choice inferInstance))

/-- Every group scheme has an actual regular quotient object over any base point. -/
theorem pointQuotient_nonempty {S T : Scheme.{u}} (G : Grp (Over S)) (b : T ⟶ S) :
    Nonempty (QuotientObject (pointAction G) T) := by
  exact ⟨regularQuotientObject (pointAction G) (b := b) (Over.homMk b (by simp))⟩

/-- The empty acted-on scheme cannot admit a quotient object over a nonempty test scheme. -/
theorem not_quotientObject_empty_nonempty {S T : Scheme.{u}} (G : Grp (Over S))
    [Nonempty T] :
    ¬ Nonempty (QuotientObject (trivialAction G (Over.mk (Scheme.emptyTo S))) T) := by
  rintro ⟨Q⟩
  obtain ⟨z, _⟩ := Q.torsor.surjective_projection.surj
    (Classical.choice (inferInstance : Nonempty T))
  exact (inferInstance : IsEmpty (∅ : Scheme.{u})).false (Q.map.left z)

end
end SHIGURE.StackGeometry
