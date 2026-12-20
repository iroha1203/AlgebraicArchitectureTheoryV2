import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Moving
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Cocycles
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Stabilizer

/-! # Identified sections of the actual solution projection

Section 20.5. We specialize to the quadruples of Construction 20.5. The
fiber arrow compares an actual transported solution with the chosen one
and the compositors are those of the admissible record data.
-/

universe b h v u w m k v' u' w' m' k' j l

noncomputable section

namespace SHIGURE.SolutionFamily.Evaluation

open CategoryTheory CategoryTheory.Pseudofunctor Sections

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
    {A : Evaluation.{b,h,v,u,w,m,k} R} {S : Records.{b,h,v',u',w',m'} U}
    {B : Evaluation.{b,h,v',u',w',m',k'} S} {J : Type j} [Category.{l} J]

/-- Local and global sections of the marked projection are compared
whenever the total categories are equivalent over the same inputs. -/
def compareSections (L : A.Total ⥤ B.Total) [L.IsEquivalence]
    (e : L ⋙ B.projection ≅ A.projection) (b : J ⥤ U) :
    Over A.projection b ≌ Over B.projection b :=
  equivalence L e b

/-- The section comparison maps every selected quadruple by the
specified comparison above the input. -/
theorem compareSections_obj (L : A.Total ⥤ B.Total) [L.IsEquivalence]
    (e : L ⋙ B.projection ≅ A.projection) (b : J ⥤ U)
    (s : Over A.projection b) (j : J) :
    ((compareSections L e b).functor.obj s).fst.obj j = L.obj (s.fst.obj j) := rfl

variable (s : Over A.projection (𝟭 U)) (a : U)

/-- The actual input change of the transported quadruple is conjugate
to the specified automorphism via the identification of the section. -/
theorem chosen_base (g : Aut a) :
    s.iso.inv.app a ≫ (s.fst.map g.hom).base ≫ s.iso.hom.app a = g.hom :=
  congrArg Iso.hom (DFunLike.congr_fun (splits_aut s a) g)

/-- An automorphism is accompanied by an isomorphism in the solution
groupoid, including both the endpoint and the value condition. -/
def chosenIso (g : Aut a) :
    (A.family.map (s.fst.map g.hom).base.toLoc).toFunctor.obj (s.fst.obj a).fiber ≅
      (s.fst.obj a).fiber :=
  asIso (s.fst.map g.hom).fiber

/-- The chosen comparison comes from the section, with no choice of a
representative of an isomorphism class. -/
theorem chosenIso_hom (g : Aut a) :
    (chosenIso s a g).hom = (s.fst.map g.hom).fiber := rfl

/-- On composites the two chosen isomorphisms have to agree with the
choice on the product, including the compositor in (20.2a). -/
theorem chosen_comp (g h : Aut a) :
    (s.fst.map (g.hom ≫ h.hom)) = s.fst.map g.hom ≫ s.fst.map h.hom ∧
    ((s.fst.map g.hom ≫ s.fst.map h.hom).fiber.fst.fst =
      (R.changes.mapComp (s.fst.map g.hom).base.toLoc (s.fst.map h.hom).base.toLoc).hom.toNatTrans.app
        (s.fst.obj a).fiber.fst.fst ≫
        (R.changes.map (s.fst.map h.hom).base.toLoc).toFunctor.map
          (chosenIso s a g).hom.fst.fst ≫ (chosenIso s a h).hom.fst.fst) :=
  ⟨s.fst.map_comp _ _, A.comp_record _ _⟩

end SHIGURE.SolutionFamily.Evaluation
