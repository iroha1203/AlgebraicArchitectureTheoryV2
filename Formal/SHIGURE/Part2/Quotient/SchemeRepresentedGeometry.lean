import Formal.SHIGURE.Part2.Quotient.RepresentedSchemeFibers

/-! # Native scheme witnesses for represented geometry

Identity scheme atlases and the terminal integer spectrum supply concrete
positive instances for the geometric predicates of Chapter 6.4. The actual
second two-fiber projection is retained as the equivalence on every test.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
open scoped Pseudofunctor.StrongTrans
attribute [local instance] uliftCategory

noncomputable section
universe u v w z

/-- Represented objects have native lifted discrete hom sets. -/
private instance representedGeometry_hom_subsingleton (X : Scheme.{u})
    (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) (x y : (representedScheme X).obj a) :
    Subsingleton (x ⟶ y) := inferInstanceAs (Subsingleton (x.down ⟶ y.down))

/-- The represented identity point has genuinely smooth identity test projections. -/
theorem representedIdentityPoint_smooth (X : Scheme.{u}) :
    RepresentablySmooth (schemePoint (representedScheme X) (representedIdentityPoint X)) := by
  intro T x
  refine ⟨representedIdentityPointRepresentation X x, ?_⟩
  change Smooth (𝟙 T)
  infer_instance

/-- The represented identity point has genuinely surjective identity test projections. -/
theorem representedIdentityPoint_surjective (X : Scheme.{u}) :
    RepresentablySurjective (schemePoint (representedScheme X) (representedIdentityPoint X)) := by
  intro T x
  refine ⟨representedIdentityPointRepresentation X x, ?_⟩
  change Surjective (𝟙 T)
  infer_instance

/-- Its identity fppf cover and the original represented point give actual local lifts. -/
theorem representedIdentityPoint_locallyEssentiallySurjective (X : Scheme.{u}) :
    LocallyEssentiallySurjective (schemePoint (representedScheme X) (representedIdentityPoint X)) := by
  intro T y
  let cover : SchemeDescent.FppfCover.{u,u} T :=
    Precoverage.ZeroHypercover.singleton (𝟙 T)
      ((Scheme.singleton_mem_precoverage_iff SchemeDescent.FppfComponent (𝟙 T)).2
        ⟨Scheme.Hom.surjective (𝟙 T), ⟨inferInstance, inferInstance⟩⟩)
  refine ⟨cover, fun _ => ⟨y, ⟨eqToIso ?_⟩⟩⟩
  apply ULift.ext
  apply Discrete.ext
  change y.down.as ≫ 𝟙 X = 𝟙 T ≫ y.down.as
  simp only [Category.comp_id, Category.id_comp]

/-- The native identity étale equivalence relation presents every scheme's actual fppf sheaf. -/
def identityEtalePresentation (X : Scheme.{u}) :
    EtaleRelationPresentation (representedSchemeAlgebraicSpace X).sheaf where
  chart := X
  relation := X
  source := 𝟙 X
  target := 𝟙 X
  source_etale := inferInstance
  target_etale := inferInstance
  quotient := 𝟙 _
  kernelPair T a b := by
    change a = b ↔ ∃! r : T ⟶ X, r ≫ 𝟙 X = a ∧ r ≫ 𝟙 X = b
    simp only [Category.comp_id]
    constructor
    · intro h
      subst b
      exact ⟨a, ⟨rfl, rfl⟩, fun r hr => hr.1⟩
    · rintro ⟨r, ⟨ha, hb⟩, _⟩
      exact ha.symm.trans hb
  locallySurjective := inferInstance

/-- Native smoothness gives actual space smoothness through the explicit identity étale chart. -/
theorem representedScheme_smoothOver {X T : Scheme.{u}} (f : X ⟶ T) (hf : Smooth f) :
    (representedSchemeAlgebraicSpace X).SmoothOver (representedSchemeMap f) := by
  refine ⟨identityEtalePresentation X, f, ⟨?_⟩, hf⟩
  refine StrongTrans.isoMk (fun a => Cat.Hom.isoMk
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
      (representedGeometry_hom_subsingleton T a _ _).elim _ _))) ?_
  intro a b k
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  exact (representedGeometry_hom_subsingleton T b _ _).elim _ _

/-- Every genuine scheme representation embeds as a space representation with the same projection. -/
def schemeRepresentationToSpace {T : Scheme.{u}} {H : SchemePF.{u}}
    {q : H.StrongTrans (representedScheme T)} (r : SchemeRepresentationOver H q) :
    SpaceRepresentationOver H q where
  total := representedSchemeAlgebraicSpace r.total
  projection := representedSchemeMap r.projection
  equivalence := r.equivalence
  over := r.over

/-- Identity test fibers are represented by the actual algebraic space attached to the test scheme. -/
theorem representedIdentityPoint_representableBySpaces (X : Scheme.{u}) :
    RepresentableBySpaces (schemePoint (representedScheme X) (representedIdentityPoint X)) :=
  fun _ x => ⟨schemeRepresentationToSpace (representedIdentityPointRepresentation X x)⟩

/-- The identity chart proves genuine space-represented smoothness of the identity atlas. -/
theorem representedIdentityPoint_spaceSmooth (X : Scheme.{u}) :
    SpaceRepresentablySmooth (schemePoint (representedScheme X) (representedIdentityPoint X)) := by
  intro T x
  refine ⟨schemeRepresentationToSpace (representedIdentityPointRepresentation X x), ?_⟩
  exact representedScheme_smoothOver (𝟙 T) inferInstance

section ThinProjection

variable {C : Type u} {B : Type v} {D : Type w}
variable [Category.{z} C] [Category.{z} B] [Category.{z} D]
variable [∀ x y : C, Subsingleton (x ⟶ y)]
variable [∀ x y : B, Subsingleton (x ⟶ y)]
variable [∀ x y : D, Subsingleton (x ⟶ y)]

omit [∀ x y : B, Subsingleton (x ⟶ y)] in
/-- Actual comma arrows retain the uniqueness of both underlying arrows. -/
private theorem representedThinComma_hom_ext {L : C ⥤ B} {R : D ⥤ B}
    {x y : IsoComma L R} (f g : x ⟶ y) : f = g := by
  apply ObjectProperty.hom_ext
  apply Comma.hom_ext <;> exact Subsingleton.elim _ _

/-- The actual inverse of the second projection uses the supplied equivalence's counit. -/
private def representedThinCommaInverse (e : C ≌ B) (R : D ⥤ B) : D ⥤ IsoComma e.functor R where
  obj x := ⟨⟨e.inverse.obj (R.obj x), x, (e.counitIso.app (R.obj x)).hom⟩, inferInstance⟩
  map f := ObjectProperty.homMk {
    left := e.inverse.map (R.map f)
    right := f
    w := Subsingleton.elim _ _ }
  map_id _ := representedThinComma_hom_ext _ _
  map_comp _ _ := representedThinComma_hom_ext _ _

/-- Every original comparison gives the actual comma-unit isomorphism. -/
private def representedThinCommaUnit (e : C ≌ B) (R : D ⥤ B) (x : IsoComma e.functor R) :
    x ≅ (representedThinCommaInverse e R).obj x.obj.right := by
  letI : IsIso x.obj.hom := x.property
  exact ObjectProperty.isoMk _ (Comma.isoMk
    (e.unitIso.app x.obj.left ≪≫ e.inverse.mapIso (asIso x.obj.hom)) (Iso.refl _)
    (Subsingleton.elim _ _))

/-- Base changing an actual equivalence of thin categories retains the actual second projection. -/
private def representedThinCommaProjectionEquivalence (e : C ≌ B) (R : D ⥤ B) :
    IsoComma e.functor R ≌ D where
  functor := ObjectProperty.ι _ ⋙ Comma.snd e.functor R
  inverse := representedThinCommaInverse e R
  unitIso := NatIso.ofComponents (representedThinCommaUnit e R)
    (fun _ => representedThinComma_hom_ext _ _)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

end ThinProjection

/-- An actual fiber equivalence between thin pseudofunctors represents every test two-fiber by T itself. -/
def thinFiberEquivalenceRepresentation {F G : SchemePF.{u}}
    [∀ a (x y : F.obj a), Subsingleton (x ⟶ y)]
    [∀ a (x y : G.obj a), Subsingleton (x ⟶ y)]
    (f : F.StrongTrans G)
    (e : ∀ a, CategoryTheory.Equivalence (F.obj a) (G.obj a))
    (h : ∀ a, (f.app a).toFunctor ≅ (e a).functor)
    {T : Scheme.{u}} (x : Fiber G T) :
    SchemeRepresentationOver (twoFiberProduct f (schemePoint G x))
      (twoFiberProjection₂ f (schemePoint G x)) := by
  let d a := representedThinCommaProjectionEquivalence ((e a).changeFunctor (h a).symm)
    ((schemePoint G x).app a).toFunctor
  let E := SchemeDescent.PseudofunctorEquivalenceOfFibers.equivalence
    (twoFiberProjection₂ f (schemePoint G x)) d (fun _ => Iso.refl _)
  exact {
    total := T
    projection := 𝟙 T
    equivalence := Bicategory.Equivalence.mkOfAdjointifyCounit
      (f := E.inv) (g := E.hom) E.counit.symm E.unit.symm
    over := E.counit ≪≫ representedSchemeIdMapIso T }

/-- The integer spectrum has exactly one actual scheme map from every test scheme. -/
private instance integerSpectrumFiber_subsingleton (S : Scheme.{0}) :
    Subsingleton (Fiber (representedScheme (Spec (CommRingCat.of ℤ))) S) where
  allEq x y := ULift.ext _ _ (Discrete.ext (specZIsTerminal.hom_ext x.down.as y.down.as))

/-- Products of the terminal scheme's point fibers still have exactly one object. -/
private instance integerSpectrumProductFiber_subsingleton (S : Scheme.{0}) :
    Subsingleton (Fiber (product (representedScheme (Spec (CommRingCat.of ℤ)))
      (representedScheme (Spec (CommRingCat.of ℤ)))) S) :=
  inferInstanceAs (Subsingleton
    (Fiber (representedScheme (Spec (CommRingCat.of ℤ))) S ×
      Fiber (representedScheme (Spec (CommRingCat.of ℤ))) S))

/-- Products of represented fibers retain native uniqueness of their two component arrows. -/
private instance representedProduct_hom_subsingleton (X Y : Scheme.{u})
    (a : LocallyDiscrete (Scheme.{u})ᵒᵖ)
    (x y : (product (representedScheme X) (representedScheme Y)).obj a) :
    Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton ((x.1 ⟶ y.1) × (x.2 ⟶ y.2)))

/-- The actual diagonal on the terminal integer scheme is an equivalence on every genuine test fiber. -/
private def integerSpectrumDiagonalEquivalence (S : Scheme.{0}) :
    Fiber (representedScheme (Spec (CommRingCat.of ℤ))) S ≌
      Fiber (product (representedScheme (Spec (CommRingCat.of ℤ)))
        (representedScheme (Spec (CommRingCat.of ℤ)))) S where
  functor := ((diagonal (representedScheme (Spec (CommRingCat.of ℤ)))).app (.mk (op S))).toFunctor
  inverse := CategoryTheory.Prod.fst _ _
  unitIso := NatIso.ofComponents (fun _ => eqToIso (Subsingleton.elim _ _))
    (fun _ => Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ => eqToIso (Subsingleton.elim _ _))
    (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- The terminal integer scheme's actual diagonal has scheme-represented all-test two-fibers. -/
theorem integerSpectrum_diagonal_representable :
    RepresentableBySchemes (diagonal (representedScheme (Spec (CommRingCat.of ℤ)))) := by
  let X := Spec (CommRingCat.of ℤ)
  letI : ∀ a (x y : (representedScheme X).obj a), Subsingleton (x ⟶ y) :=
    fun a x y => representedGeometry_hom_subsingleton X a x y
  letI : ∀ a (x y : (product (representedScheme X) (representedScheme X)).obj a),
      Subsingleton (x ⟶ y) := fun a x y => representedProduct_hom_subsingleton X X a x y
  intro T x
  exact ⟨thinFiberEquivalenceRepresentation (diagonal (representedScheme X))
    (fun a => integerSpectrumDiagonalEquivalence (unop a.as)) (fun _ => Iso.refl _) x⟩

/-- Spec ℤ is an actual algebraic stack, using its native identity scheme atlas and diagonal. -/
theorem integerSpectrum_isAlgebraicStack :
    IsAlgebraicStack (representedScheme (Spec (CommRingCat.of ℤ))) := by
  let X := Spec (CommRingCat.of ℤ)
  haveI : ∀ T, IsGroupoid (Fiber (representedScheme X) T) := representedScheme_isGroupoid X
  haveI := representedScheme_isStack X
  exact isAlgebraicStack_of_schemeAtlas (representedScheme X)
    integerSpectrum_diagonal_representable X
    (schemePoint (representedScheme X) (representedIdentityPoint X))
    (representedIdentityPoint_smooth X) (representedIdentityPoint_surjective X)

end
end SHIGURE.StackGeometry
