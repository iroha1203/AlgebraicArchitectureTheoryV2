import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsInclusion

/-! # Transport of tensor inclusion Laws in Theorem 10.3

Both inclusions have the same ordered tensor as target. Their preservation
squares therefore transport a factorization by conjugating its domain maps.
-/

namespace SHIGURE.DomainLaws
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorDomains
universe u
variable {X : Scheme.{u}} {sig : Signature.{u}} {A B : TensorDomains.Model X sig}

/-- For every model morphism in Setting 10.1, the inclusion `arrow` over
the shared list of inputs retains the preservation square of its slot. -/
theorem arrow_comm (f : A ⟶ B) {ss : List sig.SortType} (d : At sig ss) :
    (TensorDomains.read f).onDomain d.val ≫ arrow B d =
      arrow A d ≫ tensorModulesMap (TensorDomains.read f).base.hom.onSort ss := by
  rcases d with ⟨d, rfl⟩
  simp only [arrow, eqToHom_refl, Category.comp_id]
  exact (TensorDomains.read f).comm d

/-- Theorem 10.3, tensor case. An identification of models as in
Definition 10.2 transports any inclusion Law satisfied on the source. -/
theorem holds_of_iso (e : A ≅ B) (c : Clause sig) (h : Holds A c) : Holds B c := by
  obtain ⟨g, hg⟩ := (holds_iff_factor A c).mp h
  have hcancel : (TensorDomains.read e.inv).onDomain c.2.1.val ≫
      (TensorDomains.read e.hom).onDomain c.2.1.val = 𝟙 _ :=
    congrArg (fun f : B ⟶ B => (TensorDomains.read f).onDomain c.2.1.val) e.inv_hom_id
  refine (holds_iff_factor B c).mpr ⟨(TensorDomains.read e.inv).onDomain c.2.1.val ≫
    g ≫ (TensorDomains.read e.hom).onDomain c.2.2.val, ?_⟩
  rw [Category.assoc, Category.assoc, arrow_comm e.hom c.2.2, ← Category.assoc g,
    hg, ← arrow_comm e.hom c.2.1, ← Category.assoc, hcancel, Category.id_comp]

end SHIGURE.DomainLaws
