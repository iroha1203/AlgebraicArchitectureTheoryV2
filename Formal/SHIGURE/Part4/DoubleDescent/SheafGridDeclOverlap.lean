import Formal.SHIGURE.Part4.DoubleDescent.SheafGridTests

/-! # Recovering declaration maps on coefficient overlaps in Theorem 10.6

## Implementation notes

On a geometric overlap the mixed square of Definition 10.4 is a
morphism of declaration transitions. We use the full inclusion into
raw transitions after the single declaration comparison. Requiring
essential surjectivity there would ask for descent of transitions
before checking their diagonal and cocycle equations.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafCover
  SheafCover.Nerve SheafSupport SheafBridge WholeContext.Presentation
universe u v w t a b c d
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)

/-- Read the declaration data and their squares in Definition 10.4
over the actual fiber product of two coefficient charts. -/
def atOverlap (ab : C.I₀ × C.I₀) : Transition.Data (grid C K).r' (grid C K).s' ⥤
    (presentation (CoverOverlap C ab.1 ab.2) P).Raw K where
  obj A := ⟨fun i => A.obj i ab, Pi.isoMk fun z => Pi.isoApp (Pi.isoApp A.iso z) ab⟩
  map f := ⟨fun i => f.app i ab, funext fun z => congrFun (congrFun f.comm z) ab⟩

/-- Write the declaration comparisons on all overlaps in grid order,
so that both endpoints of (10.1) use the same coefficient pairs. -/
def groupOverlaps :
    (∀ ab : C.I₀ × C.I₀, (presentation (CoverOverlap C ab.1 ab.2) P).Raw K) ⥤
      Transition.Data (grid C K).r' (grid C K).s' where
  obj A := ⟨fun i ab => (A ab).obj i, Pi.isoMk fun z => Pi.isoMk fun ab => Pi.isoApp (A ab).iso z⟩
  map f := ⟨fun i ab => (f ab).app i, funext fun z => funext fun ab => congrFun (f ab).comm z⟩

/-- Evaluation inverts the regrouping on every morphism of Definition 10.4. -/
private def groupOverlapsFullyFaithful : (groupOverlaps C K).FullyFaithful where
  preimage f := fun ab => (atOverlap C K ab).map f
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The comparison on one overlap retains every map of the tested
declaration data and forgets the equations on objects. -/
def declPair (ab : C.I₀ × C.I₀) : Fiber (signature U) (CoverOverlap C ab.1 ab.2) ⥤
    (presentation (CoverOverlap C ab.1 ab.2) P).Raw K :=
  (presentation (CoverOverlap C ab.1 ab.2) P).compare K ⋙
    ((presentation (CoverOverlap C ab.1 ab.2) P).valid K).ι

/-- Apply single declaration descent to recover the vertical square
of Theorem 10.6 over one geometric overlap. -/
private theorem declPair_fullyFaithful (ab : C.I₀ × C.I₀) :
    (declPair C K ab).Full ∧ (declPair C K ab).Faithful := by
  letI := SheafSupport.compare_equiv (CoverOverlap C ab.1 ab.2) K
  unfold declPair
  exact ⟨inferInstance, inferInstance⟩

/-- The simultaneous overlap comparison for the declaration-first order. -/
def declOverlap : Overlaps C (signature U) ⥤ Transition.Data (grid C K).r' (grid C K).s' :=
  Functor.pi (declPair C K) ⋙ groupOverlaps C K

/-- The map used on each pair in (10.1) is the original declaration restriction. -/
theorem declOverlap_map {A B : Overlaps C (signature U)} (f : A ⟶ B)
    (i : K.Index) (ab : C.I₀ × C.I₀) :
    ((declOverlap C K).map f).app i ab = ((declPair C K ab).map (f ab)).app i := rfl

/-- The mixed square in Theorem 10.6 suffices for unique recovery of
all structure maps on the overlaps, including noninvertible maps. -/
theorem declOverlap_fullyFaithful : (declOverlap C K).Full ∧ (declOverlap C K).Faithful := by
  obtain ⟨full, faithful⟩ := Transition.Family.pi_fullyFaithful (declPair C K)
    (fun ab => (declPair_fullyFaithful C K ab).1) (fun ab => (declPair_fullyFaithful C K ab).2)
  letI := (groupOverlapsFullyFaithful C K).full
  letI := (groupOverlapsFullyFaithful C K).faithful
  unfold declOverlap
  exact ⟨inferInstance, inferInstance⟩

end SHIGURE.SheafGrid
