import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverComparison
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveTransport

/-! # Tensor transitions on flat overlaps of Definition 10.4

## Implementation notes

The two projections are flat, so source and target have genuine
submodules on the overlaps. The unit and triple tests use the underlying
expanded presentations. This avoids pulling a monomorphism back along
the diagonal of an arbitrary fppf covering map.
-/

noncomputable section
namespace SHIGURE.DomainCover.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  TensorDomains
universe u v w t a b c d
variable {X : Scheme.{u}} (σ : Signature.{u}) (C : FppfCover.{u,v} X)

/-- Actual partial tensor models on the coefficient charts. -/
abbrev Charts := ∀ i, TensorDomains.Model (C.X i) σ

/-- Actual models on every ordered pair, retaining the domain embeddings. -/
abbrev Overlaps := ∀ z : C.I₀ × C.I₀, TensorDomains.Model (pullback (C.f z.1) (C.f z.2)) σ

/-- Pullback of the second covering map along the first. -/
theorem flat_fst (i j : C.I₀) : Flat (pullback.fst (C.f i) (C.f j)) := by
  letI : Flat (C.f j) := (C.map_prop j).1
  infer_instance

/-- Pullback of the first covering map along the second. -/
theorem flat_snd (i j : C.I₀) : Flat (pullback.snd (C.f i) (C.f j)) := by
  letI : Flat (C.f i) := (C.map_prop i).1
  infer_instance

/-- First projection in the coefficient direction. -/
def source : Charts σ C ⥤ Overlaps σ C :=
  Functor.pi' fun z => Pi.eval (fun i => TensorDomains.Model (C.X i) σ) z.1 ⋙
    (letI := flat_fst C z.1 z.2
     pull σ (pullback.fst (C.f z.1) (C.f z.2)))

/-- Second projection in the same convention as the coefficient comparison. -/
def target : Charts σ C ⥤ Overlaps σ C :=
  Functor.pi' fun z => Pi.eval (fun i => TensorDomains.Model (C.X i) σ) z.2 ⋙
    (letI := flat_snd C z.1 z.2
     pull σ (pullback.snd (C.f z.1) (C.f z.2)))

/-- Transitions between the two flat pullbacks, before testing the equations. -/
abbrev Raw := Transition.Data (source σ C) (target σ C)

/-- Forget the predicates on the actual charts and overlaps. -/
def underlying : Raw σ C ⥤ CoeffPairs.Nerve.Raw (TensorCover.models (expanded σ)) C.f where
  obj A := ⟨fun i => (A.obj i).obj, Pi.isoMk fun z =>
    (valid σ _).ι.mapIso (Pi.isoApp A.iso z)⟩
  map m := ⟨fun i => (m.app i).hom, funext fun z => congrArg InducedCategory.Hom.hom
    (congrFun m.comm z)⟩

/-- Test the original diagonal and triple of Definition 10.4. -/
def coherent : ObjectProperty (Raw σ C) :=
  fun A => CoeffPairs.Nerve.valid (TensorCover.models (expanded σ)) C.f ((underlying σ C).obj A)

end SHIGURE.DomainCover.Nerve
