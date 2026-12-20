import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalEndpoint
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Admission

/-! # Primitive diagrams, witness records and either endpoint

## Implementation notes

Apply the locality theorem of Chapter 10 for the actual rules of Chapter 8.
A record contains all edges of the diagram, including named witnesses.
The chosen endpoint is a vertex, so both the source and the target of a
state change are covered by the same construction. Ordinary diagram edges
remain arbitrary maps and comparisons are natural isomorphisms.
-/

noncomputable section

namespace SHIGURE.SolutionFamily.Primitive

open CategoryTheory PrimitiveLocal EvaluatedDescent

variable {M N J U V : Type*} [Category M] [Category N] [Category J]
  [Category U] [IsGroupoid U] [Category V] [IsGroupoid V]
  (L : M ⥤ N) [L.IsEquivalence] (H : Tests J)
  (P : J → ObjectProperty M) (Q : J → ObjectProperty N)
  (detect : ∀ j X, P j X ↔ Q j (L.obj X))
  (stable : ∀ j {X Y}, (X ≅ Y) → Q j X → Q j Y)
  (x : J) {i : U ⥤ Core M} {j : V ⥤ Core N}
  (A : Evaluation (fixed (RealizedLocal.endpoint H P x) i))
  (B : Evaluation (fixed (RealizedLocal.endpoint H Q x) j))
  {a : U} {b : V} (δ : L.core.obj (i.obj a) ≅ j.obj b)
  (f : A.values.obj a → B.values.obj b)
  (k : Local (Discrete.functor (fun y => Discrete.mk (f y)))
    (fun y => y.as ∈ A.allowed.obj a) (fun y => y.as ∈ B.allowed.obj b))
  (z : ∀ (c : (accepts H P).FullSubcategory)
      (α : (RealizedLocal.endpoint H P x).obj c ≅ i.obj a),
    B.read b ((locality H L P Q detect stable).allowed.obj c)
      ((RealizedLocal.square (locality H L P Q detect stable) x).app c ≪≫
        L.core.mapIso α ≪≫ δ) = f (A.read a c α))

/-- Gluing for independent primitive declarations. The conditions on
equations, witnesses and identifications are handled by the Chapter 10
locality theorem. Only vertex tests and evaluation compatibility remain. -/
def gluing : A.family.obj ⟨a⟩ ≌ B.family.obj ⟨b⟩ :=
  letI : L.core.IsEquivalence := (inferInstance : L.asEquivalence.core.functor.IsEquivalence)
  let h := locality H L P Q detect stable
  admittedGluing h A B (RealizedLocal.square h x) δ f k z

/-- A restricted solution has the original diagram postcomposed by
restriction on realizations. This includes the original witness edges. -/
theorem restrict_record (y : A.family.obj ⟨a⟩) :
    ((gluing L H P Q detect stable x A B δ f k z).functor.obj y).fst.fst.obj.of =
      y.fst.fst.obj.of ⋙ L := rfl

/-- On every comparison and every declaration, restrict the given component. -/
theorem restrict_comparison {y y' : A.family.obj ⟨a⟩} (g : y ⟶ y') (v : J) :
    ((gluing L H P Q detect stable x A B δ f k z).functor.map g).fst.fst.hom.iso.hom.app v =
      L.map (g.fst.fst.hom.iso.hom.app v) := rfl

end SHIGURE.SolutionFamily.Primitive
