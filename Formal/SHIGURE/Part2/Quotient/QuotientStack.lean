import Formal.SHIGURE.Part2.Quotient.RankOneQuotientExamples
import Formal.SHIGURE.Part2.Quotient.RealizationMarkingForget
import Formal.SHIGURE.Part2.Quotient.RealizationAlgebraicStack
import Formal.SHIGURE.Part2.Quotient.RealizationAtlasRepresentation
import Formal.SHIGURE.Part2.Quotient.RealizationDiagonal
import Formal.SHIGURE.Part2.Quotient.RealizationQuotientEquivalence
import Formal.SHIGURE.Part2.Quotient.RealizationFrameFull
import Formal.SHIGURE.Part2.Quotient.RegularQuotientCharts
import Formal.SHIGURE.Part2.Schemes.FullyFaithfulLocalLifting
import Formal.SHIGURE.Part2.Schemes.PseudofunctorEquivalenceOfFibers
import Formal.SHIGURE.Part2.Quotient.QuotientStackEffectivity
import Formal.SHIGURE.Part2.Quotient.AutomorphismStabilizer
import Formal.SHIGURE.Part2.Quotient.RankDecompositionEquivalence
import Formal.SHIGURE.Part2.Quotient.RealizationFrameFaithful
import Formal.SHIGURE.Part2.Quotient.StackGeometry
import Formal.SHIGURE.Part2.Quotient.FrameTorsors
import Formal.SHIGURE.Part2.Quotient.GenericQuotientActions
import Formal.SHIGURE.Part2.Quotient.QuotientPullbackFunctor
import Formal.SHIGURE.Part2.Quotient.BasedRealizationGeometry
import Formal.SHIGURE.Part2.Quotient.RealizationFrameFunctor
import Formal.SHIGURE.Part2.Quotient.RealizationFrameTransformation
import Formal.SHIGURE.Part2.Quotient.FrameTorsorPullback
import Formal.SHIGURE.Part2.Quotient.FrameTorsorCoherence
import Formal.SHIGURE.Part2.Quotient.RankDecompositionGeometry
import Formal.SHIGURE.Part2.Quotient.RankOneEquationExamples
import Formal.SHIGURE.Part2.Families.SchemeRealizations
import Formal.SHIGURE.Part2.Families.StructuredDescent
import Formal.SHIGURE.Part2.Marked.SchemeCharts
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Polynomial.Basic

/-! # The quotient presentation of realization groupoids

Equation (6.4), Theorem 6.7, Example 6.8, and rank decomposition are
implemented by the modules imported here. All schemes are test schemes,
each object retains its map to the coefficient spectrum, and quotient
objects are actual torsors with equivariant coefficient maps.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory Pseudofunctor.StrongTrans CategoryTheory.MonObj

noncomputable section

universe u

/-- The fppf stack condition for the torsor quotient follows by gluing
torsors and their equivariant maps, not by definition of the quotient. -/
theorem quotientPseudofunctor_isStack {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) [IsAffineHom G.X.hom] :
    (quotientPseudofunctor action).IsStack SchemeDescent.fppfTopology := by
  exact quotientPseudofunctor_isStack_of_affine_group action



end

end SHIGURE.StackGeometry

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped MonoidalCategory Pseudofunctor.StrongTrans CategoryTheory.MonObj

noncomputable section

universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- The automorphism group scheme of a realization in Theorem 6.7. Its
representation, inclusion, and stabilizer interpretation are proved below. -/
def automorphismGroupScheme {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : Grp (Over T) := representedAutomorphismGroup P rank E

/-- Every test-scheme point is an actual structure-preserving automorphism
of the pulled-back realization, rather than only a carrier automorphism. -/
def automorphismGroupSchemePoints {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) (f : U ⟶ T) :
    (Over.mk f ⟶ (automorphismGroupScheme P rank E).X) ≃
      Aut ((schemeRealizationPullback P rank b f).obj E) := representedAutomorphismPoints P rank E f

/-- Pullback of structured automorphisms uses the actual realization
pullback and its coherent base-map transport. -/
def pullRealizationAut {T U V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (g : V ⟶ U)
    (a : Aut ((schemeRealizationPullback P rank b f).obj E)) :
    Aut ((schemeRealizationPullback P rank b (g ≫ f)).obj E) :=
  let e := (schemeRealizationPullbackComp P rank b f g).app E
  e.symm ≪≫ (schemeRealizationBaseMapCongr P rank (Category.assoc g f b).symm).functor.mapIso
    ((schemeRealizationPullback P rank (f ≫ b) g).mapIso a) ≪≫ e

omit [Finite sig.SortType] in
/-- The automorphism scheme represents its full test functor naturally,
rather than merely giving pointwise bijections of unrelated sets. -/
theorem automorphismGroupSchemePoints_natural [Finite sig.SortType] {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (f : U ⟶ T) (g : V ⟶ U) (a : Over.mk f ⟶ (automorphismGroupScheme P rank E).X) :
    automorphismGroupSchemePoints P rank E (g ≫ f)
      ((Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f) ≫ a) =
      pullRealizationAut P rank E f g (automorphismGroupSchemePoints P rank E f a) := by
  exact (representedAutomorphismPoints_natural P rank E
    (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f) a).trans
      (pullRealizationIsoOver_eq_native P rank E f g
        (representedAutomorphismPoints P rank E f a))

omit [Finite sig.SortType] in
/-- The automorphism representation preserves group multiplication. -/
theorem automorphismGroupSchemePoints_mul [Finite sig.SortType] {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (f : U ⟶ T) (a c : Over.mk f ⟶ (automorphismGroupScheme P rank E).X) :
    automorphismGroupSchemePoints P rank E f
      (CategoryTheory.CartesianMonoidalCategory.lift a c ≫ MonObj.mul) =
        automorphismGroupSchemePoints P rank E f a * automorphismGroupSchemePoints P rank E f c := by
  exact representedAutomorphismPoints_mul P rank E f a c

/-- The stabilizer of an actual based point under the right coefficient action. -/
def stabilizerGroupScheme {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k))
    (x : Over.mk b ⟶ Over.mk (basedSchemeBase P rank)) : Grp (Over T) := genericStabilizerGroup (basedAction P rank) b x

/-- The stabilizer's actual points are exactly the group elements
fixing the coefficient point under the specified right action. -/
def stabilizerGroupSchemePoints {T U : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k))
    (x : Over.mk b ⟶ Over.mk (basedSchemeBase P rank)) (f : U ⟶ T) :
    (Over.mk f ⟶ (stabilizerGroupScheme P rank b x).X) ≃
      {g : Over.mk (f ≫ b) ⟶ (frameGroup (k := k) (sig := sig) rank).X //
        CategoryTheory.CartesianMonoidalCategory.lift
          ((Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) ≫ x) g ≫
            (basedAction P rank).action = (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) ≫ x} :=
  (genericStabilizerPoints (basedAction P rank) b x (Over.mk f)).toEquiv

/-- The chosen frame gives its actual coefficient point in X_n. -/
def coefficientPointOfFrame {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (frame : Frames P rank E (𝟙 T)) :
    Over.mk b ⟶ Over.mk (basedSchemeBase P rank) :=
  basedPoint P rank ⟨E, fun s => frame s ≪≫ (Scheme.Modules.pullbackId T).app (E.obj.carrier s)⟩

/-- On a chosen frame, the automorphism group is the coefficient stabilizer. -/
def automorphismStabilizerIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (frame : Frames P rank E (𝟙 T)) :
    automorphismGroupScheme P rank E ≅
      stabilizerGroupScheme P rank b (coefficientPointOfFrame P rank E frame) := framedAutomorphismStabilizerIso P rank E frame

/-- The product of the carrier automorphism schemes before imposing
primitive-operation preservation. -/
def carrierAutomorphismGroupScheme {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : Grp (Over T) := representedCarrierAutomorphismGroup P rank E

/-- The ambient carrier automorphism scheme represents the actual
product of all pulled-back carrier automorphism groups. -/
def carrierAutomorphismGroupSchemePoints {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) (f : U ⟶ T) :
    (Over.mk f ⟶ (carrierAutomorphismGroupScheme P rank E).X) ≃
      ∀ s, Aut ((Scheme.Modules.pullback f).obj (E.obj.carrier s)) := representedCarrierAutomorphismPoints P rank E f

/-- The actual subgroup inclusion forgets preservation of primitive operations. -/
def automorphismInclusion {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    automorphismGroupScheme P rank E ⟶ carrierAutomorphismGroupScheme P rank E := representedAutomorphismInclusion P rank E

omit [Finite sig.SortType] in
/-- Operation-preservation equations cut out the automorphism group as
a closed subgroup, even for an infinite small family of primitives. -/
theorem automorphismInclusion_closed [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    IsClosedImmersion (automorphismInclusion P rank E).hom.hom.left := by
  change IsClosedImmersion (representedAutomorphismInclusion P rank E).hom.hom.left
  rw [representedAutomorphismInclusion_hom]
  exact representedAutomorphismInclusionHom_closed P rank E


end

end SHIGURE.RealizationFamilies.Quotient
