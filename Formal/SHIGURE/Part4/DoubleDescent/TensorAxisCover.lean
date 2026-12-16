import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisTests
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisEdge
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisBundles

/-! # Detecting tensor declaration descent on coefficient covers in Theorem 10.6

## Implementation notes

Use the original modules on each common sort. The comparison to
quasi-coherent descent detects equations of linear maps without
recovering a declaration transition in advance. This allows a test
before imposing the two equations on the raw data.
-/

noncomputable section
namespace SHIGURE.TensorAxis
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl TensorBridge DomainCover
universe u v w t a b c d
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  (K : DeclarationCover U)

/-- Only the flatness of the members is needed to restrict partial domains. -/
theorem flat_member (C : FppfCover.{u,t} S) (i : C.I₀) : Flat (C.f i) :=
  (C.map_prop i).1

attribute [local instance] flat_member

/-- Changing coefficients preserves the declaration equations of Definition 10.4. -/
theorem valid_baseChange (f : T ⟶ S) [Flat f] (A : (retainedContext S P).Raw K)
    (h : (retainedContext S P).valid K A) :
    (retainedContext T P).valid K ((baseChange K f).move A) := by
  rw [valid_iff_edges] at h ⊢
  constructor
  · intro i s hi
    rw [edge_baseChange, h.1 i s hi, CategoryTheory.Functor.map_id]
    rfl
  · intro i j k s hi hj hk
    rw [edge_baseChange, edge_baseChange, edge_baseChange, ← Functor.map_comp,
      h.2 i j k s hi hj hk]

/-- For the tensor models with domains of Theorem 10.6, a family detecting
quasi-coherent maps detects the declaration unit and cocycle. -/
theorem valid_iff_family {ι : Type t} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    [(CoeffPairs.Nerve.compare quasiCoherentModulesPseudofunctor f).Faithful]
    (A : (retainedContext S P).Raw K) :
    (retainedContext S P).valid K A ↔
      ∀ a, (retainedContext (X a) P).valid K ((baseChange K (f a)).move A) := by
  refine ⟨fun h a => valid_baseChange K (f a) A h, fun h => ?_⟩
  have tests := fun a => (valid_iff_edges K _).mp (h a)
  apply (valid_iff_edges K A).mpr
  constructor
  · intro i s hi
    have p := ((A.obj i).obj.property (.inl ⟨s,hi⟩))
    apply module_ext f p p
    intro a
    rw [CategoryTheory.Functor.map_id, ← edge_baseChange]
    exact (tests a).1 i s hi
  · intro i j k s hi hj hk
    apply module_ext f ((A.obj k).obj.property (.inl ⟨s,hk⟩)) ((A.obj i).obj.property (.inl ⟨s,hi⟩))
    intro a
    rw [Functor.map_comp, ← edge_baseChange, ← edge_baseChange, ← edge_baseChange]
    exact (tests a).2 i j k s hi hj hk

/-- The fppf case of the declaration test in Theorem 10.6. -/
theorem valid_iff_fppf (C : FppfCover.{u,t} S) (A : (retainedContext S P).Raw K) :
    (retainedContext S P).valid K A ↔
      ∀ a, (retainedContext (C.X a) P).valid K ((baseChange K (C.f a)).move A) := by
  letI := CoeffPairs.Nerve.fppf C
  exact valid_iff_family K C.f A

/-- The Zariski case with the original open family of Theorem 10.6. -/
theorem valid_iff_openCover (C : Scheme.OpenCover.{t} S) (A : (retainedContext S P).Raw K) :
    (retainedContext S P).valid K A ↔
      ∀ a, (retainedContext (C.X a) P).valid K ((baseChange K (C.f a)).move A) := by
  letI := CoeffPairs.Nerve.zariski C
  exact valid_iff_family K C.f A

end SHIGURE.TensorAxis
