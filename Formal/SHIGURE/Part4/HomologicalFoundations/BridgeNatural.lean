import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeReturn
import Formal.SHIGURE.Part4.HomologicalFoundations.GridResolution

/-! # The comparison to the middle term in the short exact sequence (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Bridge
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Grid AlgebraicTopology Opposite Simplicial

/-- Augmenting the third resolution is natural in the simplicial tower. -/
theorem toOriginal_natural {X Y : SimplicialObject (Tower A)} (g : X ⟶ Y) :
    totalMap ((double A).map g) ≫ toOriginal Y = toOriginal X ≫ (original A).map g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom (Third.edge_natural (g.app (op ⦋n⦌)))
    ((show ((double A).obj X).diagonal n from x).val n 0)

/-- After totalizing the old vertical and new free directions there
remains a simplicial family in the original horizontal variable. -/
def inner (A : CommAlgCat.{u} k) :
    SimplicialObject (Tower A) ⥤ ChainComplex (ModuleCat.{u} A) ℕ :=
  double A ⋙ totalFunctor A

variable {B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- A common source for the two comparisons in the derived category. -/
def source := (assemble A).obj (Functor.curry.obj (resolution f) ⋙ inner A)

/-- A comparison before taking the outer total. -/
def project : Functor.curry.obj (resolution f) ⋙ inner A ⟶
    Functor.curry.obj (resolution f) ⋙ original A where
  app p := toOriginal ((Functor.curry.obj (resolution f)).obj p)
  naturality _ _ g := toOriginal_natural ((Functor.curry.obj (resolution f)).map g)

/-- The component is the projection at that horizontal degree. -/
theorem project_app (i : ℕ) : (project f).app (op ⦋i⦌) =
    toOriginal (Relabel.vertical f i) := rfl

/-- The projection to the middle of the actual short exact sequence. -/
def middle : source f ⟶ (totalSequence f).X₂ :=
  (assemble A).map (project f)

/-- The first comparison of total complexes for the absolute term. -/
theorem middle_quasiIso : QuasiIso (middle f) :=
  assemble_quasiIso (project f)
    (fun i j => by rw [project_app]; exact return_surjective f i j)
    (fun i => by rw [project_app]; exact return_quasiIso f i)

end SHIGURE.Transitivity.Bridge
