import Formal.SHIGURE.Part2.Schemes.RelativeSpecOnStack
import Formal.SHIGURE.Part2.Schemes.AffineSchemeAlgebraIso
import Mathlib.CategoryTheory.Yoneda

/-! # Reconstructing algebra comparisons from actual sections

A comparison on all test sections, compatible with normalized restriction,
induces an isomorphism of the actual affine representatives by Yoneda.
Pullback of functions gives the resulting algebra-sheaf isomorphism.
-/

noncomputable section

namespace SHIGURE.SchemeDescent.QuasiCoherentAlgebraOnStack

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor

universe u a b

/-- Conjugating a proved square by ordinary equivalences preserves
naturality, without unfolding its later scheme or section arguments. -/
private theorem pointComparison_natural {A B C D S T U V : Type*}
    (e : A ≃ S) (f : B ≃ T) (g : C ≃ U) (h : D ≃ V)
    (θ : S ≃ U) (φ : T ≃ V) (a : A → B) (b : C → D)
    (r : S → T) (t : U → V)
    (ha : ∀ x, f (a x) = r (e x)) (hb : ∀ y, h (b y) = t (g y))
    (hθ : ∀ s, φ (r s) = t (θ s)) (x : A) :
    (f.trans (φ.trans h.symm)) (a x) = b ((e.trans (θ.trans g.symm)) x) := by
  apply h.injective
  change h (h.symm (φ (f (a x)))) = h (b (g.symm (θ (e x))))
  rw [h.apply_symm_apply, ha, hθ, hb, g.apply_symm_apply]

variable {F : Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{a,b}}
    (C D : QuasiCoherentAlgebraOnStack F)
    (ε : ∀ T : CoGrothendieck F, C.sections T.fiber ≃ D.sections T.fiber)

/-- B.7 identifies precomposition by an arbitrary over-test morphism
with the actual normalized restriction of its algebra section. -/
private theorem sectionsOnTest_precomp {T : Scheme.{u}}
    (b : F.obj (.mk (op T))) {Y Z : Over T} (a : Z ⟶ Y)
    (h : Y ⟶ Over.mk (C.algebra (⟨T,b⟩ : CoGrothendieck F)).projection) :
    C.sectionsOnTestEquiv Z.hom b (a ≫ h) =
      C.fiberwiseSections.normalizedSection b Y.hom a.left Z.hom (Over.w a)
        (C.sectionsOnTestEquiv Y.hom b h) := by
  apply (C.sectionsOnTestEquiv Z.hom b).symm.injective
  rw [Equiv.symm_apply_apply]
  have hn := (C.affineRepresentation b).naturality Y.hom a.left Z.hom (Over.w a)
    (C.sectionsOnTestEquiv Y.hom b h)
  have eta : (Over.homMk a.left (Over.w a) : Z ⟶ Y) = a := by ext; rfl
  dsimp only [affineRepresentation] at hn
  have hs := (C.sectionsOnTestEquiv Y.hom b).symm_apply_apply h
  exact (congrArg (fun k => k ≫ h) eta).symm.trans
    ((congrArg (fun v => (Over.homMk a.left (Over.w a) : Z ⟶ Y) ≫ v) hs).symm.trans hn.symm)

/-- The section comparison induces an equivalence on every scheme over
the fixed base, through the actual B.7 representing equivalences. -/
def sectionsComparisonPointEquiv (T : Scheme.{u}) (b : F.obj (.mk (op T))) (Y : Over T) :
    (Y ⟶ Over.mk (C.algebra (⟨T,b⟩ : CoGrothendieck F)).projection) ≃
      (Y ⟶ Over.mk (D.algebra (⟨T,b⟩ : CoGrothendieck F)).projection) :=
  (C.sectionsOnTestEquiv Y.hom b).trans
    ((ε (CoGrothendieck.domainCartesianLift b Y.hom)).trans
      (D.sectionsOnTestEquiv Y.hom b).symm)

variable (compat : ∀ {T Y Z : Scheme.{u}} (b : F.obj (.mk (op T)))
    (p : Y ⟶ T) (q : Z ⟶ Y) (r : Z ⟶ T) (equal : q ≫ p = r)
    (s : C.sections ((F.map p.op.toLoc).toFunctor.obj b)),
    ε (CoGrothendieck.domainCartesianLift b r)
        (C.fiberwiseSections.normalizedSection b p q r equal s) =
      D.fiberwiseSections.normalizedSection b p q r equal
        (ε (CoGrothendieck.domainCartesianLift b p) s))

include compat

/-- The proved normalized restriction square makes the induced point
equivalence natural on the entire category of schemes over the base. -/
theorem sectionsComparisonPointEquiv_precomp (T : Scheme.{u})
    (b : F.obj (.mk (op T))) {Y Z : Over T} (a : Z ⟶ Y)
    (h : Y ⟶ Over.mk (C.algebra (⟨T,b⟩ : CoGrothendieck F)).projection) :
    C.sectionsComparisonPointEquiv D ε T b Z (a ≫ h) =
      a ≫ C.sectionsComparisonPointEquiv D ε T b Y h := by
  exact pointComparison_natural
    (C.sectionsOnTestEquiv Y.hom b) (C.sectionsOnTestEquiv Z.hom b)
    (D.sectionsOnTestEquiv Y.hom b) (D.sectionsOnTestEquiv Z.hom b)
    (ε (CoGrothendieck.domainCartesianLift b Y.hom))
    (ε (CoGrothendieck.domainCartesianLift b Z.hom))
    (fun h => a ≫ h) (fun h => a ≫ h)
    (C.fiberwiseSections.normalizedSection b Y.hom a.left Z.hom (Over.w a))
    (D.fiberwiseSections.normalizedSection b Y.hom a.left Z.hom (Over.w a))
    (sectionsOnTest_precomp C b a) (sectionsOnTest_precomp D b a)
    (compat b Y.hom a.left Z.hom (Over.w a)) h

/-- All over-test point comparisons assemble to an isomorphism of the
two actual represented presheaves. -/
def sectionsComparisonYonedaIso (T : Scheme.{u}) (b : F.obj (.mk (op T))) :
    yoneda.obj (Over.mk (C.algebra (⟨T,b⟩ : CoGrothendieck F)).projection) ≅
      yoneda.obj (Over.mk (D.algebra (⟨T,b⟩ : CoGrothendieck F)).projection) :=
  NatIso.ofComponents (fun Y => (C.sectionsComparisonPointEquiv D ε T b Y.unop).toIso)
    (by
      intro Y Z a
      funext h
      exact C.sectionsComparisonPointEquiv_precomp D ε compat T b a.unop h)

/-- Yoneda full faithfulness reconstructs the actual isomorphism of
affine schemes over the fixed test base. -/
def sectionsComparisonOverIso (T : Scheme.{u}) (b : F.obj (.mk (op T))) :
    Over.mk (C.algebra (⟨T,b⟩ : CoGrothendieck F)).projection ≅
      Over.mk (D.algebra (⟨T,b⟩ : CoGrothendieck F)).projection :=
  (Yoneda.fullyFaithful (C := Over T)).preimageIso
    (C.sectionsComparisonYonedaIso D ε compat T b)

/-- The reconstructed scheme isomorphism acts on every over-test by
the original point comparison. -/
theorem sectionsComparisonOverIso_test (T : Scheme.{u}) (b : F.obj (.mk (op T)))
    (Y : Over T) (h : Y ⟶ Over.mk (C.algebra (⟨T,b⟩ : CoGrothendieck F)).projection) :
    h ≫ (C.sectionsComparisonOverIso D ε compat T b).hom =
      C.sectionsComparisonPointEquiv D ε T b Y h := by
  have hm := (Yoneda.fullyFaithful (C := Over T)).map_preimage
    (C.sectionsComparisonYonedaIso D ε compat T b).hom
  exact congrArg (fun η => η.app (op Y) h) hm

/-- Pullback of functions along the recovered inverse gives an actual
algebra-sheaf isomorphism on every original test scheme. -/
def sectionsComparisonAlgebraIso (T : CoGrothendieck F) :
    (C.algebra T).algebraSheaf ≅ (D.algebra T).algebraSheaf :=
  directImageStructureIso (C.sectionsComparisonOverIso D ε compat T.base T.fiber).symm

end SHIGURE.SchemeDescent.QuasiCoherentAlgebraOnStack
