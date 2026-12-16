import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisCover
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisBundles

/-! # Detecting arrows of tensor declaration data in Definition 10.4 -/

noncomputable section
namespace SHIGURE.TensorAxis
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl TensorBridge DomainCover
universe u v w t a b c d
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  (K : DeclarationCover U)

attribute [local instance] flat_member

/-- All structure-preserving linear maps are detected before testing the
declaration equations, provided the comparison detects quasi-coherent maps. -/
theorem baseChange_hom_ext {ι : Type t} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    [(CoeffPairs.Nerve.compare quasiCoherentModulesPseudofunctor f).Faithful]
    {A B : (retainedContext S P).Raw K} {m n : A ⟶ B}
    (h : ∀ a, (baseChange K (f a)).apply.map m = (baseChange K (f a)).apply.map n) :
    m = n := by
  apply Transition.hom_ext
  funext i
  apply TensorAxis.hom_ext
  intro s
  apply module_ext f ((A.obj i).obj.property (.inl s)) ((B.obj i).obj.property (.inl s))
  intro a
  rw [← baseChange_map_sort K (f a) m, ← baseChange_map_sort K (f a) n, h a]

/-- The fppf comparison of Theorem 10.6 detects morphisms of declaration data. -/
theorem fppf_hom_ext (C : FppfCover.{u,t} S)
    {A B : (retainedContext S P).Raw K} {m n : A ⟶ B}
    (h : ∀ a, (baseChange K (C.f a)).apply.map m =
      (baseChange K (C.f a)).apply.map n) : m = n := by
  letI := CoeffPairs.Nerve.fppf C
  exact baseChange_hom_ext K C.f h

/-- Detection on the given Zariski cover in Theorem 10.6. -/
theorem openCover_hom_ext (C : Scheme.OpenCover.{t} S)
    {A B : (retainedContext S P).Raw K} {m n : A ⟶ B}
    (h : ∀ a, (baseChange K (C.f a)).apply.map m =
      (baseChange K (C.f a)).apply.map n) : m = n := by
  letI := CoeffPairs.Nerve.zariski C
  exact baseChange_hom_ext K C.f h

end SHIGURE.TensorAxis
