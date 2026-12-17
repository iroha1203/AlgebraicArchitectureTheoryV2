import Formal.SHIGURE.Part4.Ariadne.FiberSquareData

/-! # Lifting endpoint triangles in Theorem 11.21 -/

noncomputable section
namespace SHIGURE.Ariadne.Endpoint
open CategoryTheory Limits ConstrainedChanges

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {P : A ⥤ B} {Q : C ⥤ D} (U : A ⥤ C) (V : B ⥤ D)
  (e : U ⋙ Q ≅ P ⋙ V) (k : B)

/-- Arrow part of `transport` for Theorem 11.21. The source comparison lifts the
underlying arrow uniquely, and faithfulness of the target comparison reflects the
triangle with the chosen endpoint identification. -/
theorem map_bijective [U.Full] [U.Faithful] [V.Faithful] (x y : EndpointFiber P k) :
    Function.Bijective ((transport U V e k).map (X := x) (Y := y)) := by
  constructor
  · intro f g h
    refine CategoricalPullback.hom_ext (U.map_injective ?_) (Subsingleton.elim _ _)
    exact congrArg (fun p : point U V e k x ⟶ point U V e k y => p.fst) h
  · intro g
    let f : x.fst ⟶ y.fst := U.preimage g.fst
    have hf : U.map f = g.fst := U.map_preimage g.fst
    have comm : P.map f ≫ y.iso.hom = x.iso.hom := by
      apply V.map_injective
      apply (cancel_epi (e.app x.fst).hom).mp
      rw [← triangle U V e k (x := x) (y := y) f, hf]
      exact endpointFiber_hom_condition Q (V.obj k) g
    exact ⟨endpointFiberHom P k f comm,
      CategoricalPullback.hom_ext hf (Subsingleton.elim _ _)⟩

end SHIGURE.Ariadne.Endpoint
