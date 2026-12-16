import Formal.SHIGURE.Part4.DoubleDescent.TensorGridTests
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveTransport

/-! # Tensor declaration maps on the coefficient overlaps of Theorem 10.6

## Implementation notes

The mixed square (10.1) gives a morphism of declaration transitions
over the fiber product. Pass from tested transitions to the full
category of raw transitions to recover this morphism. Demanding
essential surjectivity there would require every raw transition to
satisfy the declaration equations.
-/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorAxis TensorBridge WholeContext.Presentation
open DomainCover.Nerve (flat_fst flat_snd)
attribute [local instance] flat_fst flat_snd flat_member
universe u v w t a b c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)

/-- Evaluate the declaration transitions and squares of Definition 10.4
over one fiber product of the given fppf cover. -/
def atOverlap (ab : C.I₀ × C.I₀) :
    Transition.Data (grid C K).r' (grid C K).s' ⥤
      (retainedContext (pullback (C.f ab.1) (C.f ab.2)) P).Raw K where
  obj A := ⟨fun i => A.obj i ab, Pi.isoMk fun z => Pi.isoApp (Pi.isoApp A.iso z) ab⟩
  map f := ⟨fun i => f.app i ab, funext fun z => congrFun (congrFun f.comm z) ab⟩

/-- Group all fiber products by declaration piece, retaining the two
coefficient indices at both ends of (10.1). -/
def groupOverlaps :
    (∀ ab : C.I₀ × C.I₀, (retainedContext (pullback (C.f ab.1) (C.f ab.2)) P).Raw K) ⥤
      Transition.Data (grid C K).r' (grid C K).s' where
  obj A := ⟨fun i ab => (A ab).obj i, Pi.isoMk fun z => Pi.isoMk fun ab => Pi.isoApp (A ab).iso z⟩
  map f := ⟨fun i ab => (f ab).app i, funext fun z => funext fun ab => congrFun (f ab).comm z⟩

/-- Evaluation at each coefficient pair recovers the maps satisfying
the declaration squares in Definition 10.4. -/
private def groupOverlapsFullyFaithful : (groupOverlaps C K).FullyFaithful where
  preimage f := fun ab => (atOverlap C K ab).map f
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- In Theorem 10.6 restrict a tensor model on a fiber product to
the declaration cover and keep all maps between the resulting transitions. -/
def declPair (ab : C.I₀ × C.I₀) :
    Whole (pullback (C.f ab.1) (C.f ab.2)) U ⥤
      (retainedContext (pullback (C.f ab.1) (C.f ab.2)) P).Raw K :=
  (retainedContext (pullback (C.f ab.1) (C.f ab.2)) P).compare K ⋙
    ((retainedContext (pullback (C.f ab.1) (C.f ab.2)) P).valid K).ι

/-- Single declaration descent for the partial tensor models
recovers all maps on one overlap in Theorem 10.6. -/
private theorem declPair_fullyFaithful (ab : C.I₀ × C.I₀) :
    (declPair C K ab).Full ∧ (declPair C K ab).Faithful := by
  letI := retained_equiv (pullback (C.f ab.1) (C.f ab.2)) K
  unfold declPair
  exact ⟨inferInstance, inferInstance⟩

/-- Apply the declaration comparison of Theorem 10.6 simultaneously
on all actual overlaps of the fppf cover. -/
def declOverlap :
    Overlaps C U ⥤ Transition.Data (grid C K).r' (grid C K).s' :=
  Functor.pi (declPair C K) ⋙ groupOverlaps C K

/-- The map at each corner of (10.1) is the declaration restriction
of the corresponding map of tensor models. -/
theorem declOverlap_map {A B : Overlaps C U} (f : A ⟶ B)
    (i : K.Index) (ab : C.I₀ × C.I₀) :
    ((declOverlap C K).map f).app i ab =
      ((declPair C K ab).map (f ab)).app i := rfl

/-- For Theorem 10.6, compatibility with the declaration transitions
suffices for unique recovery of all maps over the coefficient overlaps. -/
theorem declOverlap_fullyFaithful :
    (declOverlap C K).Full ∧ (declOverlap C K).Faithful := by
  obtain ⟨full, faithful⟩ := Transition.Family.pi_fullyFaithful (declPair C K)
    (fun ab => (declPair_fullyFaithful C K ab).1)
    (fun ab => (declPair_fullyFaithful C K ab).2)
  letI := (groupOverlapsFullyFaithful C K).full
  letI := (groupOverlapsFullyFaithful C K).faithful
  unfold declOverlap
  exact ⟨inferInstance, inferInstance⟩

end SHIGURE.TensorGrid
