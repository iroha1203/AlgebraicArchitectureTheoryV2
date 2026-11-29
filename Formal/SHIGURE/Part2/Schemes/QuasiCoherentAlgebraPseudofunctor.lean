import Formal.SHIGURE.Part2.Schemes.AlgebraOperations
import Formal.SHIGURE.Part2.Schemes.AlgebraModulePullback
import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # The actual quasi-coherent algebra pseudofunctor

Appendix B.5 and B.7 use algebras under the actual structure sheaf, all
algebra maps, and inverse image followed by extension of scalars along
every scheme morphism. This file retains those fibers and pullbacks.

## Implementation notes

The identity and composition comparisons are the canonical left-adjoint
comparisons of the actual algebra direct images. Their coherence follows
from the standard adjunction composition API. Quasi-coherence is a
fiberwise property, so restriction to it keeps every algebra map and the
same actual scheme base category.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory Opposite

noncomputable section

universe u

/-- The direct-image composition comparison for the identity on the source scheme is its identity
 comparison followed by the functor unitor. -/
private theorem pushforwardAlgebra_comp_id {X Y : Scheme.{u}} (f : Y ⟶ X) :
    pushforwardAlgebraComp f (𝟙 Y) =
      Functor.isoWhiskerRight (pushforwardAlgebraId Y) (pushforwardAlgebra f) ≪≫
        (pushforwardAlgebra f).leftUnitor := by
  apply Iso.ext
  apply NatTrans.ext
  funext C
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  ext1
  funext U
  rfl

/-- The direct-image composition comparison for the identity on the target scheme agrees with the
 corresponding functor unitor. -/
private theorem pushforwardAlgebra_id_comp {X Y : Scheme.{u}} (f : Y ⟶ X) :
    pushforwardAlgebraComp (𝟙 X) f =
      Functor.isoWhiskerLeft (pushforwardAlgebra f) (pushforwardAlgebraId X) ≪≫
        (pushforwardAlgebra f).rightUnitor := by
  apply Iso.ext
  apply NatTrans.ext
  funext C
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  ext1
  funext U
  rfl

/-- The two canonical ways of composing three algebra direct images agree after reassociating the
 functors. -/
private theorem pushforwardAlgebra_assoc {W X Y Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (h : W ⟶ Z) :
    Functor.isoWhiskerLeft (pushforwardAlgebra h) (pushforwardAlgebraComp f g) ≪≫
      pushforwardAlgebraComp (g ≫ f) h =
    (Functor.associator (pushforwardAlgebra h) (pushforwardAlgebra g) (pushforwardAlgebra f)).symm ≪≫
      Functor.isoWhiskerRight (pushforwardAlgebraComp g h) (pushforwardAlgebra f) ≪≫
        pushforwardAlgebraComp f (h ≫ g) := by
  apply Iso.ext
  apply NatTrans.ext
  funext C
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  ext1
  funext U
  rfl

/-- Composition of actual algebra pullbacks satisfies the associativity
comparison, by the canonical adjoint composition theorem. -/
theorem pullbackAlgebraComp_assoc {W X Y Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (h : W ⟶ Z) :
    Functor.isoWhiskerLeft (pullbackAlgebra f) (pullbackAlgebraComp g h) ≪≫
        pullbackAlgebraComp f (h ≫ g) =
      (Functor.associator (pullbackAlgebra f) (pullbackAlgebra g) (pullbackAlgebra h)).symm ≪≫
        Functor.isoWhiskerRight (pullbackAlgebraComp f g) (pullbackAlgebra h) ≪≫
          pullbackAlgebraComp (g ≫ f) h :=
  Adjunction.leftAdjointCompIso_assoc
    (pullbackAlgebraAdjunction f) (pullbackAlgebraAdjunction g) (pullbackAlgebraAdjunction h)
    (pullbackAlgebraAdjunction (g ≫ f)) (pullbackAlgebraAdjunction (h ≫ g))
    (pullbackAlgebraAdjunction ((h ≫ g) ≫ f))
    (pushforwardAlgebraComp f g) (pushforwardAlgebraComp g h)
    (pushforwardAlgebraComp f (h ≫ g)) (pushforwardAlgebraComp (g ≫ f) h)
    (pushforwardAlgebra_assoc f g h)

/-- Inserting the identity at the base gives the actual pullback left
unitor, via the canonical identity comparison of adjoints. -/
theorem pullbackAlgebraComp_id_comp {X Y : Scheme.{u}} (f : Y ⟶ X) :
    pullbackAlgebraComp (𝟙 X) f =
      Functor.isoWhiskerRight (pullbackAlgebraId X) (pullbackAlgebra f) ≪≫
        (pullbackAlgebra f).leftUnitor :=
  Adjunction.leftAdjointCompIso_id_comp (pullbackAlgebraAdjunction (𝟙 X))
    (pullbackAlgebraAdjunction f) (pushforwardAlgebraComp (𝟙 X) f) (pushforwardAlgebraId X)
    (pushforwardAlgebra_id_comp f)

/-- Inserting the identity at the source gives the actual pullback
right unitor, via the canonical identity comparison of adjoints. -/
theorem pullbackAlgebraComp_comp_id {X Y : Scheme.{u}} (f : Y ⟶ X) :
    pullbackAlgebraComp f (𝟙 Y) =
      Functor.isoWhiskerLeft (pullbackAlgebra f) (pullbackAlgebraId Y) ≪≫
        (pullbackAlgebra f).rightUnitor :=
  Adjunction.leftAdjointCompIso_comp_id (pullbackAlgebraAdjunction f)
    (pullbackAlgebraAdjunction (𝟙 Y)) (pushforwardAlgebraComp f (𝟙 Y)) (pushforwardAlgebraId Y)
    (pushforwardAlgebra_comp_id f)

/-- The algebra pullback composition comparisons satisfy the associativity equation required by the
 pseudofunctor, including its map-label equality. -/
private theorem algebraPseudofunctor_associativity {W X Y Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (h : W ⟶ Z) :
    (pullbackAlgebraComp (g ≫ f) h).inv ≫
      Functor.whiskerRight (pullbackAlgebraComp f g).inv (pullbackAlgebra h) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (pullbackAlgebra f) (pullbackAlgebraComp g h).hom ≫
      (pullbackAlgebraComp f (h ≫ g)).hom = eqToHom (by simp) := by
  let e₁ := pullbackAlgebraComp (g ≫ f) h
  let e₂ := Functor.isoWhiskerRight (pullbackAlgebraComp f g) (pullbackAlgebra h)
  let e₃ := Functor.isoWhiskerLeft (pullbackAlgebra f) (pullbackAlgebraComp g h)
  let e₄ := pullbackAlgebraComp f (h ≫ g)
  change e₁.inv ≫ e₂.inv ≫ (Functor.associator _ _ _).hom ≫ e₃.hom ≫ e₄.hom = _
  have eq : e₃.hom ≫ e₄.hom = (Functor.associator _ _ _).inv ≫ e₂.hom ≫ e₁.hom :=
    congrArg Iso.hom (pullbackAlgebraComp_assoc f g h)
  simp [eq]

/-- The identity comparison at the target scheme cancels the corresponding algebra pullback
 composition constraint. -/
private theorem algebraPseudofunctor_left_unitality {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (pullbackAlgebraComp (𝟙 X) f).inv ≫
      Functor.whiskerRight (pullbackAlgebraId X).hom (pullbackAlgebra f) ≫
      (Functor.leftUnitor _).hom = eqToHom (by simp) := by
  let e₁ := pullbackAlgebraComp (𝟙 X) f
  let e₂ := Functor.isoWhiskerRight (pullbackAlgebraId X) (pullbackAlgebra f)
  let e₃ := (pullbackAlgebra f).leftUnitor
  change e₁.inv ≫ e₂.hom ≫ e₃.hom = _
  have eq : e₁.hom = e₂.hom ≫ e₃.hom := congrArg Iso.hom (pullbackAlgebraComp_id_comp f)
  simp [← eq]

/-- The identity comparison at the source scheme cancels the corresponding algebra pullback
 composition constraint. -/
private theorem algebraPseudofunctor_right_unitality {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (pullbackAlgebraComp f (𝟙 Y)).inv ≫
      Functor.whiskerLeft (pullbackAlgebra f) (pullbackAlgebraId Y).hom ≫
      (Functor.rightUnitor _).hom = eqToHom (by simp) := by
  let e₁ := pullbackAlgebraComp f (𝟙 Y)
  let e₂ := Functor.isoWhiskerLeft (pullbackAlgebra f) (pullbackAlgebraId Y)
  let e₃ := (pullbackAlgebra f).rightUnitor
  change e₁.inv ≫ e₂.hom ≫ e₃.hom = _
  have eq : e₁.hom = e₂.hom ≫ e₃.hom := congrArg Iso.hom (pullbackAlgebraComp_comp_id f)
  simp [← eq]

attribute [local simp] algebraPseudofunctor_associativity algebraPseudofunctor_left_unitality
  algebraPseudofunctor_right_unitality in
/-- Algebras under the actual structure sheaf, with all algebra maps,
form a pseudofunctor on the opposite of the full scheme category. -/
def sheafAlgebrasPseudofunctor : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1} :=
  LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (Under X.unop.sheaf))
    (fun f => (pullbackAlgebra f.unop).toCatHom)
    (fun X => Cat.Hom.isoMk (pullbackAlgebraId X.unop))
    (fun f g => Cat.Hom.isoMk (pullbackAlgebraComp f.unop g.unop).symm)

/-- Quasi-coherence is a fiberwise property of the actual sheaf-algebra
pseudofunctor; no morphisms are removed when restricting the fibers. -/
def quasiCoherentSheafAlgebrasProperty : sheafAlgebrasPseudofunctor.{u}.ObjectProperty where
  prop X C := IsQuasiCoherentSheafAlgebra (X := X.as.unop) C

/-- Actual algebra pullback preserves quasi-coherence, so the sheaf-algebra pseudofunctor restricts
 to the quasi-coherent fibers. -/
private theorem quasiCoherentSheafAlgebrasProperty_closed :
    quasiCoherentSheafAlgebrasProperty.{u}.IsClosedUnderMapObj where
  map_obj qc f := qc.pullback f.as.unop

/-- Actual quasi-coherent algebras and every algebra morphism, with
actual algebra pullback along all scheme morphisms. -/
def quasiCoherentSheafAlgebrasPseudofunctor :
    Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1} :=
  letI := quasiCoherentSheafAlgebrasProperty_closed
  quasiCoherentSheafAlgebrasProperty.fullsubcategory

end

end SHIGURE.SchemeDescent
