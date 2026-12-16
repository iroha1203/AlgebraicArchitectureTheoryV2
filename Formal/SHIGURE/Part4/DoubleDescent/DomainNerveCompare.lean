import Formal.SHIGURE.Part4.DoubleDescent.DomainNerveData
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveEquivalence

/-! # The coefficient comparison with domains on every overlap of Definition 10.4

## Implementation notes

Use the same linear maps and isomorphisms as the pairwise comparison
of Theorem 10.3. Both ends on a double overlap have actual domains
by flatness, so the full subcategory accepts each transition. The
diagonal and triple equations are tested in the expanded signature.
-/

noncomputable section
namespace SHIGURE.DomainCover.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  TensorDomains
universe u v w t a b c d
variable {X : Scheme.{u}} (σ : Signature.{u}) (C : FppfCover.{u,v} X)

/-- Retain all domain conditions at the two ends of every transition. -/
def pack (D : Data σ C) : (coherent σ C).FullSubcategory :=
  ⟨⟨fun i => ⟨D.obj.obj i, D.property i⟩,
    Pi.isoMk fun z => ObjectProperty.isoMk _ (D.obj.overlap z.1 z.2)⟩,
    D.obj.unit, D.obj.cocycle⟩

/-- Keep all compatible linear families when retaining domains on overlaps. -/
def encode : Data σ C ⥤ (coherent σ C).FullSubcategory where
  obj := pack σ C
  map m := ObjectProperty.homMk ⟨fun i =>
    ObjectProperty.homMk (((CoeffPairs.extend _ _).map m.hom).hom i), by
      funext z
      apply ObjectProperty.hom_ext
      exact CoeffPairs.squares m.hom z.1 z.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forget only the domain predicates on overlaps, retaining those on charts. -/
def pairs (A : (coherent σ C).FullSubcategory) : Data σ C :=
  ⟨CoeffPairs.Nerve.pairs ⟨(underlying σ C).obj A.obj,A.property⟩,
    fun i => (A.obj.obj i).property⟩

/-- Compatible maps are recovered with the same chart components. -/
def fullyFaithfulEncode : (encode σ C).FullyFaithful where
  preimage {D E} m := ObjectProperty.homMk
    (CoeffPairs.ofSquares (D := D.obj) (E := E.obj) (fun i => (m.hom.app i).hom)
      (fun i j => congrArg InducedCategory.Hom.hom (congrFun m.hom.comm (i,j))))
  map_preimage _ := rfl
  preimage_map m := ObjectProperty.hom_ext _ (CoeffPairs.ofSquares_squares m.hom)

/-- Imposing the domain tests on overlaps preserves the entire descent category. -/
theorem encode_equiv : (encode σ C).IsEquivalence where
  faithful := (fullyFaithfulEncode σ C).faithful
  full := (fullyFaithfulEncode σ C).full
  essSurj := (encode σ C).essSurj_of_surj fun A => ⟨pairs σ C A, rfl⟩

/-- The comparison at each coefficient chart and each ordered pair. -/
def compare := comparison σ C ⋙ encode σ C

/-- Effectivity for the flat tensor coefficient axis of Theorem 10.6. -/
theorem compare_equiv : (compare σ C).IsEquivalence := by
  letI := isEquivalence σ C
  letI := encode_equiv σ C
  unfold compare
  infer_instance

end SHIGURE.DomainCover.Nerve
