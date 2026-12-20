import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Sections
import Mathlib.CategoryTheory.Endomorphism

/-! # Coherent lifts of automorphisms supplied by a section

Section 20.5. The lift must respect composition. We conjugate by the
specified projection mark, so that a lift over an identified input
is compared with the original automorphism of the input.
-/

universe c c' u j d d' v k

noncomputable section

namespace SHIGURE.SolutionFamily.Sections

open CategoryTheory CategoryTheory.Limits ConstrainedChanges

variable {C : Type c} [Category.{d} C] {C' : Type c'} [Category.{d'} C']
  {U : Type u} [Category.{v} U] {J : Type j} [Category.{k} J]
  {p : C ⥤ U} {p' : C' ⥤ U} (L : C ⥤ C') (e : L ⋙ p' ≅ p)

variable (s : Over p (𝟭 U)) (a : U)

/-- The homomorphism from automorphisms of a selected object to
automorphisms of the specified input. -/
def projectedAut : Aut (s.fst.obj a) →* Aut a :=
  (Aut.autMulEquivOfIso (s.iso.app a)).toMonoidHom.comp (p.mapAut _)

/-- The projected automorphism is conjugated by the input mark. -/
theorem projectedAut_hom (g : Aut (s.fst.obj a)) :
    (projectedAut s a g).hom = s.iso.inv.app a ≫ p.map g.hom ≫ s.iso.hom.app a := rfl

/-- Functoriality of a section supplies a group splitting at every input.
In particular the comparisons chosen over the automorphisms must agree
with all their products. -/
theorem splits_aut :
    (projectedAut s a).comp (s.fst.mapAut a) = MonoidHom.id (Aut a) := by
  ext g
  change (projectedAut s a (s.fst.mapIso g)).hom = g.hom
  rw [projectedAut_hom]
  have hn := s.iso.hom.naturality g.hom
  change p.map (s.fst.map g.hom) ≫ s.iso.hom.app a = s.iso.hom.app a ≫ g.hom at hn
  rw [Functor.mapIso_hom, hn, ← Category.assoc]
  simp

/-- Each visible automorphism must in particular admit a lift. -/
theorem projectedAut_surjective : Function.Surjective (projectedAut s a) := by
  intro g
  exact ⟨s.fst.mapIso g, DFunLike.congr_fun (splits_aut s a) g⟩

end SHIGURE.SolutionFamily.Sections
