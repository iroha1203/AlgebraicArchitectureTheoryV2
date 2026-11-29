import Formal.SHIGURE.Part2.Quotient.StackGeometry
import Formal.SHIGURE.Part2.Schemes.PseudofunctorEquivalenceOfFibers

/-! # Actual fibers of the identity point of a represented scheme

The identity point of a represented scheme gives its identity atlas.
Every actual two-fiber product with a test point is represented over the
test scheme T by T itself, with projection the native identity of T.
This supplies the identity atlas used by the fixed-set splitting in 6.5.

## Implementation notes
The existing second projection is retained as the forward strong
transformation. Its actual comma fibers have explicit canonical inverses.
The fiberwise equivalence theorem constructs its inverse transformation,
and its counit identifies the represented projection with the identity.
No completed scheme representation is accepted as an input.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
open scoped Pseudofunctor.StrongTrans
attribute [local instance] uliftCategory

noncomputable section

universe u v w

/-- The identity scheme morphism is the identity test point of its
actual represented groupoid pseudofunctor. -/
def representedIdentityPoint (X : Scheme.{u}) : Fiber (representedScheme X) X :=
  ULift.up (Discrete.mk (𝟙 X))

/-- Represented fibers retain uniqueness of arrows through their actual
bundled category structure, as their native lifted discrete hom sets. -/
private instance representedObj_hom_subsingleton (X : Scheme.{u})
    (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) (x y : (representedScheme X).obj a) :
    Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (x.down ⟶ y.down))

/-- The actual identity-point component sends a test map h to h ≫ id,
which is naturally the same native represented point h. -/
def representedIdentityPointAppIso (X S : Scheme.{u}) :
    ((schemePoint (representedScheme X) (representedIdentityPoint X)).app
      (.mk (op S))).toFunctor ≅ 𝟭 (Fiber (representedScheme X) S) :=
  NatIso.ofComponents (fun x => eqToIso (by
    apply ULift.ext
    apply Discrete.ext
    change x.down.as ≫ 𝟙 X = x.down.as
    exact Category.comp_id _)) (by
      intro x y f
      exact (representedObj_hom_subsingleton X (.mk (op S)) _ _).elim _ _)

section ThinComma

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
variable [∀ x y : C, Subsingleton (x ⟶ y)] [∀ x y : D, Subsingleton (x ⟶ y)]

/-- Parallel actual comma arrows are equal when both original categories
have unique parallel arrows; no equality of comma objects is imposed. -/
private theorem thinIsoComma_hom_ext {L : C ⥤ C} {R : D ⥤ C}
    {x y : IsoComma L R} (f g : x ⟶ y) : f = g := by
  apply ObjectProperty.hom_ext
  apply Comma.hom_ext <;> exact Subsingleton.elim _ _

/-- The explicit inverse of the second comma projection for a functor
naturally identified with the identity. -/
private def thinIsoCommaInverse (L : C ⥤ C) (R : D ⥤ C) (e : L ≅ 𝟭 C) :
    D ⥤ IsoComma L R where
  obj y := ⟨⟨R.obj y, y, (e.app (R.obj y)).hom⟩, inferInstance⟩
  map f := ObjectProperty.homMk {
    left := R.map f
    right := f
    w := Subsingleton.elim _ _ }
  map_id _ := thinIsoComma_hom_ext _ _
  map_comp _ _ := thinIsoComma_hom_ext _ _

/-- Every original comma representative is isomorphic to the explicit
canonical one, through its original comparison and the given identity iso. -/
private def thinIsoCommaUnit (L : C ⥤ C) (R : D ⥤ C) (e : L ≅ 𝟭 C)
    (x : IsoComma L R) :
    x ≅ (thinIsoCommaInverse L R e).obj x.obj.right := by
  letI : IsIso x.obj.hom := x.property
  exact ObjectProperty.isoMk _ (Comma.isoMk
    ((e.app x.obj.left).symm ≪≫ asIso x.obj.hom) (Iso.refl _)
    (Subsingleton.elim _ _))

/-- The actual second comma projection is an equivalence, with the
canonical inverse, original-comparison unit and identity counit. -/
private def thinIsoCommaProjectionEquivalence (L : C ⥤ C) (R : D ⥤ C)
    (e : L ≅ 𝟭 C) : IsoComma L R ≌ D where
  functor := ObjectProperty.ι _ ⋙ Comma.snd L R
  inverse := thinIsoCommaInverse L R e
  unitIso := NatIso.ofComponents (thinIsoCommaUnit L R e)
    (fun _ => thinIsoComma_hom_ext _ _)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

end ThinComma

/-- On every test scheme, the actual second projection of the identity
point's two-fiber product is an equivalence of its full comma categories. -/
def representedIdentityPointFiberEquivalence (X : Scheme.{u}) {T : Scheme.{u}}
    (x : Fiber (representedScheme X) T) (S : Scheme.{u}) :
    Fiber (twoFiberProduct
      (schemePoint (representedScheme X) (representedIdentityPoint X))
      (schemePoint (representedScheme X) x)) S ≌ Fiber (representedScheme T) S := by
  letI : ∀ a b : Fiber (representedScheme X) S, Subsingleton (a ⟶ b) :=
    fun a b => representedObj_hom_subsingleton X (.mk (op S)) a b
  letI : ∀ a b : Fiber (representedScheme T) S, Subsingleton (a ⟶ b) :=
    fun a b => representedObj_hom_subsingleton T (.mk (op S)) a b
  exact thinIsoCommaProjectionEquivalence _ _ (representedIdentityPointAppIso X S)

/-- The actual second projection is an equivalence of all-scheme
pseudofunctors, constructed from its explicit comma-fiber equivalences. -/
def representedIdentityPointProjectionEquivalence (X : Scheme.{u}) {T : Scheme.{u}}
    (x : Fiber (representedScheme X) T) : Bicategory.Equivalence
      (twoFiberProduct (schemePoint (representedScheme X) (representedIdentityPoint X))
        (schemePoint (representedScheme X) x)) (representedScheme T) :=
  SchemeDescent.PseudofunctorEquivalenceOfFibers.equivalence
    (twoFiberProjection₂ (schemePoint (representedScheme X) (representedIdentityPoint X))
      (schemePoint (representedScheme X) x))
    (fun a => representedIdentityPointFiberEquivalence X x (unop a.as))
    (fun _ => Iso.refl _)

/-- The second projection is precisely the forward arrow of the
constructed pseudofunctor equivalence. -/
theorem representedIdentityPointProjectionEquivalence_hom (X : Scheme.{u}) {T : Scheme.{u}}
    (x : Fiber (representedScheme X) T) :
    (representedIdentityPointProjectionEquivalence X x).hom =
      twoFiberProjection₂ (schemePoint (representedScheme X) (representedIdentityPoint X))
        (schemePoint (representedScheme X) x) := rfl

/-- The identity strong transformation of a represented scheme is the
transformation of its native identity scheme map. -/
def representedSchemeIdMapIso (T : Scheme.{u}) :
    TransIso (𝟙 (representedScheme T)) (representedSchemeMap (𝟙 T)) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
    (NatIso.ofComponents (fun x => eqToIso (by
      apply ULift.ext
      apply Discrete.ext
      change x.down.as = x.down.as ≫ 𝟙 T
      exact (Category.comp_id _).symm)) (by
        intro x y f
        exact (representedObj_hom_subsingleton T a _ _).elim _ _))) (by
    intro a b f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact (representedObj_hom_subsingleton T b _ _).elim _ _)

/-- Every actual test two-fiber of the represented identity point is
represented over T by T itself and its native identity projection. -/
@[simps! total projection]
def representedIdentityPointRepresentation (X : Scheme.{u}) {T : Scheme.{u}}
    (x : Fiber (representedScheme X) T) :
    SchemeRepresentationOver
      (twoFiberProduct (schemePoint (representedScheme X) (representedIdentityPoint X))
        (schemePoint (representedScheme X) x))
      (twoFiberProjection₂ (schemePoint (representedScheme X) (representedIdentityPoint X))
        (schemePoint (representedScheme X) x)) where
  total := T
  projection := 𝟙 T
  equivalence := Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := (representedIdentityPointProjectionEquivalence X x).inv)
    (g := (representedIdentityPointProjectionEquivalence X x).hom)
    (representedIdentityPointProjectionEquivalence X x).counit.symm
    (representedIdentityPointProjectionEquivalence X x).unit.symm
  over := (representedIdentityPointProjectionEquivalence X x).counit ≪≫ representedSchemeIdMapIso T

/-- The represented identity point is represented by schemes on every
actual test two-fiber, retaining its entire groupoid and projection. -/
theorem representedIdentityPoint_representable (X : Scheme.{u}) :
    RepresentableBySchemes (schemePoint (representedScheme X) (representedIdentityPoint X)) :=
  fun _ x => ⟨representedIdentityPointRepresentation X x⟩

/-- Every represented identity-atlas test fiber has a flat, locally
finitely presented and surjective projection, because that projection is id. -/
theorem representedIdentityPoint_fppf (X : Scheme.{u}) :
    SchemeMorphProperty (schemePoint (representedScheme X) (representedIdentityPoint X))
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f ∧ Surjective f) := by
  intro T x
  refine ⟨representedIdentityPointRepresentation X x, ?_⟩
  change Flat (𝟙 T) ∧ LocallyOfFinitePresentation (𝟙 T) ∧ Surjective (𝟙 T)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end
end SHIGURE.StackGeometry
