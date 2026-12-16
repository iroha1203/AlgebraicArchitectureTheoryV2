import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclChange
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputNaturality
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputFiniteness
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialCoordinates

/-! # Degree-bounded primitive declarations of Setting 10.1

## Implementation notes

Take actual vector bundles, with no chosen frames. Arguments are indexed
by occurrences, including repeated sorts. Preservation is tested on
sections over every test scheme, without a polynomial presentation of a map.
-/

noncomputable section
namespace SHIGURE.PolyDecl
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields

universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} {S : Scheme.{u}}

/-- Finite locally free modules and all their linear maps. -/
abbrev Bundle (S : Scheme.{u}) :=
  (show ObjectProperty S.Modules from IsFiniteLocallyFreeModule).FullSubcategory

/-- Natural transformations with the independent affine degree test of Chapter 7. -/
abbrev Bounded (I O : S.Modules) (n : ℕ) :=
  {η : SheafNaturalMap I O // HasSheafDegreeLE I O n η}

/-- Commutation on all points, also for noninvertible linear maps. -/
def Square {I O J Q : S.Modules} {n : ℕ} (a : Bounded I O n) (b : Bounded J Q n)
    (f : I ⟶ J) (g : O ⟶ Q) : Prop :=
  ∀ (T : Scheme.{u}) (p : T ⟶ S) (x : ModulePoint I p),
    a.val.app T p x ≫ (Scheme.Modules.pullback p).map g =
      b.val.app T p (x ≫ (Scheme.Modules.pullback p).map f)

/-- Identity maps preserve every operation. -/
theorem Square.identity {I O : S.Modules} {n : ℕ} (a : Bounded I O n) :
    Square a a (𝟙 I) (𝟙 O) := by
  intro T p x
  simp

/-- Compose the two diagrams over the very same test scheme. -/
theorem Square.compose {I O J Q K R : S.Modules} {n : ℕ}
    {a : Bounded I O n} {b : Bounded J Q n} {c : Bounded K R n}
    {f : I ⟶ J} {g : O ⟶ Q} {h : J ⟶ K} {k : Q ⟶ R}
    (u : Square a b f g) (v : Square b c h k) : Square a c (f ≫ h) (g ≫ k) := by
  intro T p x
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← Category.assoc,
    u T p x, v T p _, Category.assoc]

/-- Identity components preserve precisely equal interpretations. -/
theorem square_id_iff {I O : S.Modules} {n : ℕ} (a b : Bounded I O n) :
    Square a b (𝟙 I) (𝟙 O) ↔ a = b := by
  refine ⟨fun h => Subtype.ext (SheafNaturalMap.ext ?_), ?_⟩
  · intro T p x
    simpa using h T p x
  · rintro rfl
    exact Square.identity _

variable (S)

/-- Coproduct indexed by all positions of the profile, even the empty profile. -/
def inputs (Γ : List (SortName U)) : (SortName U → Bundle S) ⥤ S.Modules where
  obj A := polynomialInputModule (fun i => (A i).obj) Γ
  map m := polynomialInputModuleMap (fun i => (m i).hom) Γ
  map_id A := polynomialInputModuleMap_id (fun i => (A i).obj) Γ
  map_comp f g := polynomialInputModuleMap_comp (fun i => (f i).hom) (fun i => (g i).hom) Γ

/-- The output module at the specified sort. -/
def output (s : SortName U) : (SortName U → Bundle S) ⥤ S.Modules where
  obj A := (A s).obj
  map m := (m s).hom

variable (d : Declaration P)

/-- The same all-test semantics applies to total operations and quantities. -/
def polynomial (a : Arity (SortName (scope d))) (n : ℕ) :
    DeclFields.Field.{u,u+1,u,u+1} (Bundle S) d where
  Value X := Bounded ((inputs S a.inputs).obj (slots X))
    ((output S a.output).obj (slots X)) n
  Pres x y m := Square x y ((inputs S a.inputs).map (slotsMap m))
    ((output S a.output).map (slotsMap m))
  identity {X} x := by
    change Square x x ((inputs S a.inputs).map (𝟙 (slots X)))
      ((output S a.output).map (𝟙 (slots X)))
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact Square.identity x
  compose {X Y Z x y z f g} h k := by
    change Square x z ((inputs S a.inputs).map (slotsMap f ≫ slotsMap g))
      ((output S a.output).map (slotsMap f ≫ slotsMap g))
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    exact Square.compose h k

end SHIGURE.PolyDecl
