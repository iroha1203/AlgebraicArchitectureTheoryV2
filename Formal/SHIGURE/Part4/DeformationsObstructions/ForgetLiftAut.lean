import Formal.SHIGURE.Part4.DeformationsObstructions.ForgetLiftFiber
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.CategoryTheory.Endomorphism

/-!
# Automorphisms of a lift with specified reduction (Setting 12.1)

Implementation notes. The first projection of the groupoid fiber preserves
composition. Its image on automorphisms is the kernel of reduction, since
the specified identification can be cancelled. A set of compatible arrows
alone would leave the group operation implicit.
-/

noncomputable section
namespace SHIGURE.Unmarked
open CategoryTheory Limits ConstrainedChanges
universe u v w t
variable {C : Type u} {M : Type w} [Groupoid.{v} C] [Groupoid.{t} M] (F : C ⥤ M) (D : M)

/-- For the chosen reduction isomorphism in Setting 12.1, kernel membership
is precisely the comparison condition used to construct `autEquiv`. -/
theorem mem_ker_mapAut_iff (x : Lifts F D) (a : Aut x.fst) :
    a ∈ (F.mapAut x.fst).ker ↔ F.map a.hom ≫ x.iso.hom = x.iso.hom := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have e : F.map a.hom = 𝟙 _ := congrArg (fun b : Aut (F.obj x.fst) => b.hom) h
    rw [e, Category.id_comp]
  · intro h
    apply Aut.ext
    change F.map a.hom = 𝟙 _
    rw [← cancel_mono x.iso.hom, Category.id_comp]
    exact h

/-- The automorphism group of a lift in Setting 12.1 consists of exactly
the automorphisms of the lifted realization reducing to the identity. -/
def autEquiv (x : Lifts F D) : Aut x ≃* (F.mapAut x.fst).ker where
  toFun a := ⟨(CategoricalPullback.π₁ F _).mapAut x a,
    (mem_ker_mapAut_iff F D x _).mpr (endpointFiber_hom_condition F D a.hom)⟩
  invFun b := CategoricalPullback.mkIso (x := x) (y := x) b.val (Iso.refl x.snd) (by
    change F.map b.val.hom ≫ x.iso.hom = x.iso.hom ≫ 𝟙 _
    rw [Category.comp_id]
    exact (mem_ker_mapAut_iff F D x _).mp b.property)
  left_inv _ := Aut.ext (CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _))
  right_inv _ := Subtype.ext (Aut.ext rfl)
  map_mul' _ _ := Subtype.ext (Aut.ext rfl)

/-- The forward comparison of `autEquiv` keeps the underlying realization map. -/
theorem autEquiv_apply_hom (x : Lifts F D) (a : Aut x) :
    (autEquiv F D x a).val.hom = a.hom.fst := rfl

/-- The inverse comparison of `autEquiv` lifts the given map without changing it. -/
theorem autEquiv_symm_apply_hom_fst (x : Lifts F D) (b : (F.mapAut x.fst).ker) :
    ((autEquiv F D x).symm b).hom.fst = b.val.hom := rfl

end SHIGURE.Unmarked
