import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-! # Transport and comparison on an evaluated endpoint pullback

When the evaluated value is unchanged, the actual pullback map transports
the original record and keeps its specified subset witness. A comparison
between the record transports lifts with that same witness.
-/

universe u₁ v₁ u₂ v₂ u₃

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {C : Type u₁} [Groupoid.{v₁} C] {D : Type u₂} [Groupoid.{v₂} D]
  {E : Type u₃} (source : C ⥤ Discrete E) (target : D ⥤ Discrete E) (V : Set E)

/-- Lift an actual record transport preserving the evaluated value, using
the identity on the permitted subset and on all its comparison arrows. -/
def evaluatedPullbackTransport (F : C ⥤ D)
    (value : ∀ x, (target.obj (F.obj x)).as = (source.obj x).as) :
    EvaluatedFiber source V ⥤ EvaluatedFiber target V :=
  pullbackMap F (𝟭 _) (𝟭 _)
    (NatIso.ofComponents (fun x => eqToIso (congrArg Discrete.mk (value x))) (by
      intros
      apply Subsingleton.elim))
    (Iso.refl _)

/-- Lift the original record comparison to the same evaluated pullback.
Only the value leg is discrete. Naturality on the record leg is the actual
naturality of the supplied record comparison. -/
def evaluatedPullbackTransportComparison (F G : C ⥤ D) (κ : F ≅ G)
    (valueF : ∀ x, (target.obj (F.obj x)).as = (source.obj x).as)
    (valueG : ∀ x, (target.obj (G.obj x)).as = (source.obj x).as) :
    evaluatedPullbackTransport source target V F valueF ≅
      evaluatedPullbackTransport source target V G valueG :=
  NatIso.ofComponents (fun x =>
    CategoricalPullback.mkIso (κ.app x.fst) (Iso.refl _) (by apply Subsingleton.elim)) (by
    intro x y f
    apply CategoricalPullback.hom_ext
    · exact κ.hom.naturality f.fst
    · apply Subsingleton.elim)

/-- The lifted comparison retains the actual comparison on the record leg. -/
theorem evaluatedPullbackTransportComparison_hom_fst (F G : C ⥤ D) (κ : F ≅ G)
    (valueF : ∀ x, (target.obj (F.obj x)).as = (source.obj x).as)
    (valueG : ∀ x, (target.obj (G.obj x)).as = (source.obj x).as)
    (x : EvaluatedFiber source V) :
    ((evaluatedPullbackTransportComparison source target V F G κ valueF valueG).hom.app x).fst =
      κ.hom.app x.fst := rfl

end SHIGURE.ConstrainedChanges
