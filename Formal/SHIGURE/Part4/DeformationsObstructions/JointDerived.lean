import Formal.SHIGURE.Part4.DeformationsObstructions.JointPoints
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossIso
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossSufficient

/-!
# The derived intersection of primitive Law families (Theorem 12.9)

Implementation notes. Every group and map below uses the two ideals of
the common ambient algebra. Use the augmentation to read degree zero,
so its target is the same quotient algebra representing joint solutions.
-/

noncomputable section
namespace SHIGURE.LawIntersection.Family
open CategoryTheory DerivedTensor RingTheory.Sequence
universe u
variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] (F G : Family k B)

/-- The cochain complex of the two primitive Law families. -/
abbrev intersection := derived F.ideal G.ideal

/-- Formula (12.4), the quotient representing joint solutions in degree zero. -/
def classical : (F.intersection G).homology 0 ≅ factor (F.ideal ⊔ G.ideal) :=
  zero F.ideal G.ideal

/-- Each class has an ambient representative valid simultaneously at every
joint solution. The evaluation does not choose a lift depending on the point. -/
theorem classical_evaluation (x : (F.intersection G).homology 0) :
    ∃ b : B, (F.classical G).hom x = Ideal.Quotient.mk (F.ideal ⊔ G.ideal) b ∧
      ∀ {R : Type u} [CommRing R] [Algebra k R] (p : F.Solutions G R),
        F.points G p ((F.classical G).hom x) = p.val b := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((F.classical G).hom x :
    B ⧸ (F.ideal ⊔ G.ideal))
  refine ⟨b, hb.symm, ?_⟩
  intro R _ _ p
  rw [← hb]
  rfl

/-- Formula (12.4) for all nonpositive degrees. -/
def cohomology (n : ℕ) : (F.intersection G).homology (-(n : ℤ)) ≅
    tor (factor F.ideal) (factor G.ideal) n :=
  negative F.ideal G.ideal n

/-- The extra cohomology in degree −1 is the intersection modulo the product. -/
def redundancy :
    (F.intersection G).homology (-1) ≅ ModuleCat.of B (excess F.ideal G.ideal) :=
  F.cohomology G 1 ≪≫ (first F.ideal G.ideal).toModuleIso

/-- The quasi-isomorphism criterion for the actual two primitive families. -/
theorem classical_iff :
    QuasiIso (comparison F.ideal G.ideal) ↔
      ∀ n : ℕ, Limits.IsZero (tor (factor F.ideal) (factor G.ideal) (n+1)) :=
  comparison_iff _ _

/-- Either flatness assumption or a common regular generating list suffices. -/
theorem sufficient (h : (Module.Flat B (B ⧸ F.ideal) ∨ Module.Flat B (B ⧸ G.ideal)) ∨
    ∃ rs : List B, F.ideal = Ideal.ofList rs ∧ IsWeaklyRegular B rs ∧
      IsWeaklyRegular (B ⧸ G.ideal) rs) :
    QuasiIso (comparison F.ideal G.ideal) := by
  rcases h with hf | ⟨rs, hI, hB, hG⟩
  · exact comparison_of_flat _ _ hf
  · exact comparison_of_regular _ _ rs hI hB hG

end SHIGURE.LawIntersection.Family
