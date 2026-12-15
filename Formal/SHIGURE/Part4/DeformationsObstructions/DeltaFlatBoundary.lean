import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatLift
import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatWitness

/-!
# Exact functors commute with homology boundaries (Theorem 12.9)

Use the same three test morphisms in both snake computations. The source
maps epimorphically onto homology and exactness preserves this epimorphism.
-/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory Limits HomologicalComplex
universe u v
variable {C : Type u} {D : Type v} [Category C] [Category D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {T : ShortComplex (ChainComplex C ℕ)} (h : T.ShortExact)

include h in
/-- Exactness of the termwise image of a short exact sequence. -/
theorem imageExact : (T.map (F.mapHomologicalComplex _)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  haveI := h.mono_f
  haveI := h.epi_g
  intro n
  haveI := (h.map (eval C _ n)).mono_f
  haveI := (h.map (eval C _ n)).epi_g
  exact (h.map (eval C _ n)).map F

variable [EnoughProjectives C]

/-- The connecting morphism on the image sequence is the image of the
original connecting morphism under the homology isomorphisms. -/
theorem boundary_natural (n : ℕ) :
    F.map (h.δ (n+1) n (by simp)) ≫ ((T.X₁.sc n).mapHomologyIso F).inv =
      ((T.X₃.sc (n+1)).mapHomologyIso F).inv ≫
        (imageExact F h).δ (n+1) n (by simp) := by
  obtain ⟨A, z, hz, b, a, hb, ha, he⟩ := representatives h n
  let U := T.map (F.mapHomologicalComplex _)
  have hz' : F.map z ≫ U.X₃.d (n+1) n = 0 := by
    change F.map z ≫ F.map _ = 0
    rw [← F.map_comp, hz, F.map_zero]
  have hb' : F.map b ≫ U.g.f (n+1) = F.map z := by
    exact (F.map_comp _ _).symm.trans (congrArg F.map hb)
  have ha' : F.map a ≫ U.f.f n = F.map b ≫ U.X₂.d (n+1) n := by
    exact (F.map_comp _ _).symm.trans ((congrArg F.map ha).trans (F.map_comp _ _))
  let j := (ComplexShape.down ℕ).next n
  have e := h.δ_eq (n+1) n (by simp) z hz b hb a ha j rfl
  have e' := (imageExact F h).δ_eq (n+1) n (by simp) (F.map z) hz'
    (F.map b) hb' (F.map a) ha' j rfl
  rw [← cancel_epi (F.map (T.X₃.liftCycles z n (by simp) hz ≫ T.X₃.homologyπ (n+1))),
    ← Category.assoc, ← Functor.map_comp, Category.assoc, e,
    ← Category.assoc, extend_class F T.X₃ (by simp) z hz hz', Category.assoc]
  erw [e']
  exact extend_class F T.X₁ rfl a _ _

end SHIGURE.DerivedTensor.FlatChange
