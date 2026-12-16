import Formal.SHIGURE.Part4.DoubleDescent.PolyGridTests
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveTransport

/-! # Polynomial declaration maps on the coefficient overlaps of Theorem 10.6

## Implementation notes

The mixed square (10.1) gives a morphism of declaration transitions
over the fiber product. Pass from tested transitions to the full
category of raw transitions to recover this morphism. Demanding
essential surjectivity there would require every raw transition to
satisfy the declaration equations.
-/

noncomputable section
namespace SHIGURE.PolyGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected PolySupport PolyBridge WholeContext.Presentation
open CoeffPairs.Nerve (DiagramRestriction)
universe u v w t a b' c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)

/-- Evaluate the declaration transitions and squares of Definition 10.4
over one fiber product of the given fppf cover. -/
def atOverlap (ab : C.I₀ × C.I₀) :
    Transition.Data (grid C r b K).r' (grid C r b K).s' ⥤
      (wholeContext r b (pullback (C.f ab.1) (C.f ab.2))).Raw K where
  obj A := ⟨fun i => A.obj i ab, Pi.isoMk fun z => Pi.isoApp (Pi.isoApp A.iso z) ab⟩
  map f := ⟨fun i => f.app i ab, funext fun z => congrFun (congrFun f.comm z) ab⟩

/-- Group all fiber products by declaration piece, retaining the two
coefficient indices at both ends of (10.1). -/
def groupOverlaps :
    (∀ ab : C.I₀ × C.I₀, (wholeContext r b (pullback (C.f ab.1) (C.f ab.2))).Raw K) ⥤
      Transition.Data (grid C r b K).r' (grid C r b K).s' where
  obj A := ⟨fun i ab => (A ab).obj i, Pi.isoMk fun z => Pi.isoMk fun ab => Pi.isoApp (A ab).iso z⟩
  map f := ⟨fun i ab => (f ab).app i, funext fun z => funext fun ab => congrFun (f ab).comm z⟩

/-- Evaluation at each coefficient pair recovers the maps satisfying
the declaration squares in Definition 10.4. -/
private def groupOverlapsFullyFaithful : (groupOverlaps C r b K).FullyFaithful where
  preimage f := fun ab => (atOverlap C r b K ab).map f
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- In Theorem 10.6 restrict a polynomial model on a fiber product to
the declaration cover and keep all maps between the resulting transitions. -/
def declPair (ab : C.I₀ × C.I₀) :
    Whole r b (pullback (C.f ab.1) (C.f ab.2)) U ⥤
      (wholeContext r b (pullback (C.f ab.1) (C.f ab.2))).Raw K :=
  (wholeContext r b (pullback (C.f ab.1) (C.f ab.2))).compare K ⋙
    ((wholeContext r b (pullback (C.f ab.1) (C.f ab.2))).valid K).ι

/-- Single declaration descent for the total polynomial fragment
recovers all maps on one overlap in Theorem 10.6. -/
private theorem declPair_fullyFaithful (ab : C.I₀ × C.I₀) :
    (declPair C r b K ab).Full ∧ (declPair C r b K ab).Faithful := by
  letI := PolySupport.compare_equiv r b (pullback (C.f ab.1) (C.f ab.2)) K
  unfold declPair
  exact ⟨inferInstance, inferInstance⟩

/-- Apply the declaration comparison of Theorem 10.6 simultaneously
on all actual overlaps of the fppf cover. -/
def declOverlap :
    Overlaps C r b U ⥤ Transition.Data (grid C r b K).r' (grid C r b K).s' :=
  Functor.pi (declPair C r b K) ⋙ groupOverlaps C r b K

/-- The map at each corner of (10.1) is the declaration restriction
of the corresponding map of polynomial models. -/
theorem declOverlap_map {A B : Overlaps C r b U} (f : A ⟶ B)
    (i : K.Index) (ab : C.I₀ × C.I₀) :
    ((declOverlap C r b K).map f).app i ab =
      ((declPair C r b K ab).map (f ab)).app i := rfl

/-- For Theorem 10.6, compatibility with the declaration transitions
suffices for unique recovery of all maps over the coefficient overlaps. -/
theorem declOverlap_fullyFaithful :
    (declOverlap C r b K).Full ∧ (declOverlap C r b K).Faithful := by
  obtain ⟨full, faithful⟩ := Transition.Family.pi_fullyFaithful (declPair C r b K)
    (fun ab => (declPair_fullyFaithful C r b K ab).1)
    (fun ab => (declPair_fullyFaithful C r b K ab).2)
  letI := (groupOverlapsFullyFaithful C r b K).full
  letI := (groupOverlapsFullyFaithful C r b K).faithful
  unfold declOverlap
  exact ⟨inferInstance, inferInstance⟩

end SHIGURE.PolyGrid
