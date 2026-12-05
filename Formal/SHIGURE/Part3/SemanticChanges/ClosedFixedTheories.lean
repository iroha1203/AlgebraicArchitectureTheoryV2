import Formal.SHIGURE.Part1.NameOnlyComposition
import Formal.SHIGURE.Part1.FixedModels
import Mathlib.CategoryTheory.Comma.Over.Basic

/-! # Theories with a closed fixed vocabulary

Definition 2.2 and Setting 7.1 retain the whole closed subsignature.
The category is induced from mathlib's under category of the actual quotient
Theory category. Thus arbitrary interpretation classes are allowed, and the
fixed triangle does not select a literal representative or a proof tree.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- A theory with a specified closed inclusion of the common fixed vocabulary. -/
structure ClosedFixedTheory (K : Signature.{u}) where
  /-- The original theory, with all its required Laws. -/
  theory : Theory.{u}
  /-- The original closed typed-name inclusion. -/
  names : Subsignature K theory.signature

namespace ClosedFixedTheory

variable {K : Signature.{u}}

/-- The actual name interpretation makes a fixed theory an under-category object. -/
def toUnder (P : ClosedFixedTheory K) : Under K.emptyTheory :=
  Under.mk P.names.val.ambientHom

/-- The category inherits its laws from the under category of quotient theories. -/
instance category : Category.{u} (ClosedFixedTheory K) :=
  inferInstanceAs (Category (InducedCategory (Under K.emptyTheory) toUnder))

/-- An arrow of closed fixed theories, retaining its quotient triangle. -/
abbrev Hom (P Q : ClosedFixedTheory K) := P ⟶ Q

namespace Hom

variable {P Q R : ClosedFixedTheory K}

/-- Read the original quotient theory arrow of a fixed-theory morphism. -/
def theoryHom (f : Hom P Q) : P.theory ⟶ Q.theory := f.hom.right

/-- The full fixed vocabulary commutes in the actual quotient Theory category. -/
theorem triangle (f : Hom P Q) :
    P.names.val.ambientHom ≫ f.theoryHom = Q.names.val.ambientHom :=
  Under.w f.hom

/-- Every quotient theory arrow with the fixed triangle is an allowed morphism. -/
def mk (f : P.theory ⟶ Q.theory)
    (w : P.names.val.ambientHom ≫ f = Q.names.val.ambientHom) : Hom P Q :=
  InducedCategory.homMk (Under.homMk f w)

/-- Constructing a morphism retains the given quotient arrow. -/
theorem theoryHom_mk (f : P.theory ⟶ Q.theory)
    (w : P.names.val.ambientHom ≫ f = Q.names.val.ambientHom) :
    (mk f w).theoryHom = f := rfl

/-- Fixed-theory arrows are determined by the underlying quotient arrow. -/
@[ext] theorem ext {f g : Hom P Q} (h : f.theoryHom = g.theoryHom) : f = g :=
  InducedCategory.hom_ext (Under.UnderMorphism.ext h)

/-- The underlying arrow of an identity is the actual theory identity. -/
theorem theoryHom_id (P : ClosedFixedTheory K) :
    (theoryHom (𝟙 P)) = 𝟙 P.theory := rfl

/-- Composition retains the original order of quotient theory arrows. -/
theorem theoryHom_comp (f : Hom P Q) (g : Hom Q R) :
    theoryHom (f ≫ g) = f.theoryHom ≫ g.theoryHom := rfl

/-- The fixed triangle determines each fixed sort, without a literal representative. -/
theorem sortMap_fixed (f : Hom P Q) (s : K.SortType) :
    Theory.sortMap f.theoryHom (P.names.val.onSort s) = Q.names.val.onSort s := by
  have h := congrArg Theory.sortMap (triangle f)
  rw [Theory.sortMap_comp, SignatureNames.ambientHom_sortMap,
    SignatureNames.ambientHom_sortMap] at h
  exact congrFun h s

end Hom

/-- Forget the fixed vocabulary while retaining the original theory and all arrow data. -/
def forget : ClosedFixedTheory K ⥤ Theory.{u} where
  obj P := P.theory
  map f := Hom.theoryHom f

/-- The forgetful functor is faithful because the under triangle is a proposition. -/
instance forgetFaithful : (forget (K := K)).Faithful where
  map_injective := Hom.ext

/-- The existing category of actual models with the entire prescribed fixed reduct. -/
abbrev fixedModels (P : ClosedFixedTheory K) (D : Structure K) :=
  FixedModel P.theory P.names D

end ClosedFixedTheory
end SHIGURE.SemanticChanges
