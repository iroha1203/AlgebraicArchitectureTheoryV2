import Formal.SHIGURE.Part4.DoubleDescent.DomainNerveData
import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsEquations

/-! # Detecting a change at only one end of a coefficient transition

## Implementation notes

The diagonal test of Definition 10.4 identifies a single pulled back
endomorphism. Cancel the actual identity-pullback comparison at each
chart. Requiring a self-transition to equal an identity on the entire
fiber product would not express this test for fppf covers.
-/

noncomputable section
namespace SHIGURE.DomainCover.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  TensorDomains
universe u v w t a b c d
variable {X : Scheme.{u}} (σ : Signature.{u}) (C : FppfCover.{u,v} X)

/-- Modify only the source of a transition between the two flat pullbacks. -/
def alter (A : Raw σ C) (e : A.obj ≅ A.obj) : Raw σ C :=
  ⟨A.obj, (source σ C).mapIso e ≪≫ A.iso⟩

/-- Changing just that end preserves normalization only for the identity. -/
theorem alter_eq_id (A : Raw σ C) (e : A.obj ≅ A.obj)
    (h : coherent σ C A) (k : coherent σ C (alter σ C A e)) : e.hom = 𝟙 _ := by
  let F := TensorCover.models (expanded σ)
  let B := (underlying σ C).obj A
  let m : B.obj ⟶ B.obj := fun i => (e.hom i).hom
  let p := CoeffPairs.Nerve.source F C.f
  let L := CoeffPairs.Nerve.equations F C.f
  let s := L.diag.comparison.src.hom.app B.obj
  let t := L.diag.comparison.tgt.inv.app B.obj
  let G := L.diag.restrict
  have n : L.vertex.map m ≫ s = s ≫ G.map (p.map m) :=
    L.diag.comparison.src.hom.naturality m
  have u : s ≫ G.map B.iso.hom ≫ t = 𝟙 _ :=
    ((CoeffPairs.Nerve.equations_iff F C.f B).mpr h).1
  have v : s ≫ G.map (p.map m ≫ B.iso.hom) ≫ t = 𝟙 _ :=
    ((CoeffPairs.Nerve.equations_iff F C.f ((underlying σ C).obj (alter σ C A e))).mpr k).1
  rw [G.map_comp, Category.assoc, ← Category.assoc, ← n, Category.assoc, u] at v
  have d : L.vertex.map m = 𝟙 _ := (Category.comp_id _).symm.trans v
  funext a
  apply ObjectProperty.hom_ext
  let w := Cat.Hom.toNatIso (F.mapId (.mk (Opposite.op (C.X a))))
  have z : w.hom.app (B.obj a) ≫ m a = w.hom.app (B.obj a) :=
    (w.hom.naturality (m a)).symm.trans ((congrArg (fun g => g ≫ w.hom.app (B.obj a))
      (congrFun d a)).trans (Category.id_comp _))
  exact (cancel_epi (w.hom.app (B.obj a))).mp (z.trans (Category.comp_id _).symm)

end SHIGURE.DomainCover.Nerve
