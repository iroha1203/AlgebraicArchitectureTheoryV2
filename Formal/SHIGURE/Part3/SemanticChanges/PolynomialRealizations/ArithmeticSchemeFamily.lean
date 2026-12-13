import Formal.SHIGURE.Part2.AffineFoundations
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTheory
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticBaseRows
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticFullRows
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily

/-! # Locally free models with scalar Laws over k-schemes

## Implementation notes

For the coefficient and interpretation actions of Proposition 7.9(4), the
structure map of each k-scheme supplies all scalars for Definition 6.1.
Reindexing before taking full subcategories keeps the native module
comparisons of Setting 7.1. Choosing new trivializations would lose the
given pullback comparisons on arbitrary schemes.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticTheory

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open LocallyFreePolynomialModels (schemeRows scheme_unit_natural scheme_comp_natural)

variable {k : Type u} [CommRing k]

/-- The structural scalar map for Definition 6.1 is natural on k-schemes. -/
theorem scheme_scalars {X Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X) :
    (specGlobalHom Y.hom).hom = f.left.appTop.hom.comp (specGlobalHom X.hom).hom := by
  have h := specGlobalHom_precomp f.left X.hom
  rw [Over.w f] at h
  exact congrArg (fun a : CommRingCat.of k ⟶ Γ(Y.left, ⊤) => a.hom) h

/-- All the scalar Laws of Definition 6.1 hold after any change of k-scheme. -/
theorem localModels_pullback (T : ArithmeticTheory k)
    {X Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X)
    {A : LocallyFreePolynomialModels X.left T.theory.obj}
    (h : T.localModels (X := X.left) (specGlobalHom X.hom).hom A) :
    T.localModels (X := Y.left) (specGlobalHom Y.hom).hom (A.pullback f.left) := by
  rw [scheme_scalars f]
  intro j
  exact (A.str.satisfiesLaw_pullback_iff (specGlobalHom X.hom).hom f.left
    (T.law j).2.2).mpr (fun W q => h j W (q ≫ f.left))

/-- Select k-schemes and the underlying interpretations of Setting 7.1. -/
private def ambientRows (k : Type u) [CommRing k] :=
  (schemeRows.baseRows (Over.forget (Spec (CommRingCat.of k))).op).reindex
    (forget (k := k)).op

/-- Evaluate the extra equations at the structural scalars in the ambient rows. -/
private def schemeLaws (T : (ArithmeticTheory k)ᵒᵖ) :
    ((ambientRows k).coeff T).ObjectProperty where
  prop X := T.unop.localModels (X := X.as.unop.left) (specGlobalHom X.as.unop.hom).hom

/-- The coefficient maps preserve the full subcategories of lawful objects. -/
local instance schemeLawsClosed (T : (ArithmeticTheory k)ᵒᵖ) :
    (schemeLaws T).IsClosedUnderMapObj where
  map_obj {_X _Y A} h f := localModels_pullback T.unop f.as.unop (A := A) h

variable {X Y Z : (Over (Spec (CommRingCat.of k)))ᵒᵖ}

/-- An allowed interpretation acts on the same lawful objects over each k-scheme. -/
private theorem schemeLaws_pull (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ)
    {T S : (ArithmeticTheory k)ᵒᵖ} (i : T ⟶ S) (A : (schemeLaws T).Obj (.mk X)) :
    (schemeLaws S).prop (.mk X) (((ambientRows k).pull X i).toFunctor.obj A.obj) :=
  i.unop.property.2 X.unop.left (specGlobalHom X.unop.hom).hom A.obj A.property

/-- Naturality of the native unit survives both reindexings in Setting 7.1. -/
private theorem ambient_unit (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ) :
    (ambientRows k).UnitNatural X :=
  (schemeRows.baseRows (Over.forget (Spec (CommRingCat.of k))).op).reindex_unitNatural
    (forget (k := k)).op (schemeRows.baseRows_unitNatural _ scheme_unit_natural) X

/-- Naturality of the native compositor survives both reindexings in Setting 7.1. -/
private theorem ambient_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (ambientRows k).CompNatural f g :=
  (schemeRows.baseRows (Over.forget (Spec (CommRingCat.of k))).op).reindex_compNatural
    (forget (k := k)).op (schemeRows.baseRows_compNatural _ scheme_comp_natural) f g

/-- The two actions on lawful objects before currying in Setting 7.1. -/
def schemeLawRows (k : Type u) [CommRing k] :=
  (ambientRows k).fullRows schemeLaws schemeLaws_pull

/-- Restrict the ambient unit square to the scalar Laws of Definition 6.1. -/
theorem schemeLawRows_unit (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ) :
    (schemeLawRows k).UnitNatural X :=
  (ambientRows k).fullRows_unitNatural schemeLaws schemeLaws_pull ambient_unit X

/-- Restrict the ambient composition square to the same full subcategories. -/
theorem schemeLawRows_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (schemeLawRows k).CompNatural f g :=
  (ambientRows k).fullRows_compNatural schemeLaws schemeLaws_pull ambient_comp f g

/-- The locally free family in Setting 7.1 for k-schemes and scalar equations. -/
def schemeFamily (k : Type u) [CommRing k] :
    CoefficientTheoryFamily (Over (Spec (CommRingCat.of k)))ᵒᵖ (ArithmeticTheory k) :=
  (schemeLawRows k).assemble schemeLawRows_unit schemeLawRows_comp

/-- The full fiber of Definition 6.1, evaluated at the structural scalars. -/
abbrev SchemeModels (T : ArithmeticTheory k) (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ) :=
  (T.localModels (X := X.unop.left) (specGlobalHom X.unop.hom).hom).FullSubcategory

/-- Read the fiber of `schemeFamily` as all locally free models satisfying the scalar Laws. -/
@[simp] theorem schemeFamily_fiber (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ)
    (T : ArithmeticTheory k) :
    (schemeFamily k).fiber X T = Cat.of (T.SchemeModels X) := rfl

variable {S T : ArithmeticTheory k}

/-- The theory unit of Setting 7.1 comes from identity of the full restricted functors. -/
theorem schemeFamily_theoryUnit (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ)
    (T : ArithmeticTheory k) :
    (schemeFamily k).theoryUnit X T =
      eqToIso (congrArg Cat.Hom.toFunctor ((schemeLawRows k).pull_id X (op T))).symm :=
  (schemeLawRows k).readUnit schemeLawRows_unit schemeLawRows_comp X T

/-- The theory compositor uses equality for the composite of the two allowed arrows. -/
theorem schemeFamily_theoryComposition (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ)
    {U : ArithmeticTheory k} (i : S ⟶ T) (j : T ⟶ U) :
    (schemeFamily k).theoryComposition X i j =
      eqToIso (congrArg Cat.Hom.toFunctor ((schemeLawRows k).pull_comp X j.op i.op)).symm :=
  (schemeLawRows k).readComp schemeLawRows_unit schemeLawRows_comp X i j

/-- Interchange in Setting 7.1 uses the full restricted scheme and interpretation square. -/
theorem schemeFamily_interchange (f : X ⟶ Y) (i : S ⟶ T) :
    (schemeFamily k).interchange f i =
      eqToIso (congrArg Cat.Hom.toFunctor ((schemeLawRows k).square f i.op)) :=
  (schemeLawRows k).readInterchange schemeLawRows_unit schemeLawRows_comp f i

/-- The quotient interpretation acts on each object by the original local model pullback. -/
theorem schemeFamily_pull_obj (i : S ⟶ T) (A : T.SchemeModels X) :
    (show S.SchemeModels X from ((schemeFamily k).theoryPullback X i).obj A).obj =
      (LocallyFreePolynomialModels.PolynomialTheory.modelPullback
        (X := X.unop.left) i.val).obj A.obj := rfl

/-- Every arrow of the full fiber retains its original interpreted map. -/
theorem schemeFamily_pull_map (i : S ⟶ T) {A B : T.SchemeModels X} (a : A ⟶ B) :
    (S.localModels (X := X.unop.left) (specGlobalHom X.unop.hom).hom).ι.map
      (((schemeFamily k).theoryPullback X i).map a) =
      (LocallyFreePolynomialModels.PolynomialTheory.modelPullback
        (X := X.unop.left) i.val).map a.hom := rfl

/-- After inclusion, the whole action of a permitted representative is typed substitution. -/
theorem schemeFamily_pull_representative (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ)
    (i : Interpretation S.theory.obj T.theory.obj)
    (h : Permitted (S := S) (T := T) (ObjectProperty.homMk (Theory.ofInterpretation i))) :
    (schemeFamily k).theoryPullback X
        (⟨ObjectProperty.homMk (Theory.ofInterpretation i), h⟩ : S ⟶ T) ⋙
      (S.localModels (X := X.unop.left) (specGlobalHom X.unop.hom).hom).ι =
    (T.localModels (X := X.unop.left) (specGlobalHom X.unop.hom).hom).ι ⋙
      LocallyFreePolynomialModels.interpretationPullbackFunctor i := rfl

/-- Native scheme pullback computes coefficient change on each lawful object. -/
theorem schemeFamily_change_obj (f : X ⟶ Y) (A : T.SchemeModels X) :
    (show T.SchemeModels Y from ((schemeFamily k).coefficientChange f T).obj A).obj =
      A.obj.pullback f.unop.left := rfl

/-- Coefficient change retains every sheaf map, including noninvertible ones. -/
theorem schemeFamily_change_map (f : X ⟶ Y) {A B : T.SchemeModels X} (a : A ⟶ B) :
    (T.localModels (X := Y.unop.left) (specGlobalHom Y.unop.hom).hom).ι.map
      (((schemeFamily k).coefficientChange f T).map a) = a.hom.pullback f.unop.left := rfl

end SHIGURE.PolynomialRealizations.ArithmeticTheory
