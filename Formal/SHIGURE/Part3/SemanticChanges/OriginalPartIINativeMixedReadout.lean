import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeMixedSquare
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerve

/-! Mixed coherence on the original primitive modes and all finite chains. -/

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe j jh m h q qh

noncomputable section

namespace SHIGURE.SemanticChanges.OriginalPartII
namespace NativeTheoryPullbacks

variable {J : Type j} [Category.{jh} J]
variable {K K₁ K₂ L : Type q} [Category.{qh} K] [Category.{qh} K₁]
variable [Category.{qh} K₂] [Category.{qh} L]
variable {D : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K}
variable {D₁ : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K₁}
variable {D₂ : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K₂}
variable {E : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J L}
variable {M : K} {M₁ : K₁} {M₂ : K₂} {N : L}

/-- The two routes have one coherent modification. Naturality follows from
the native pullback squares, which are equalities in both routes. -/
def mixedModification
    (P : ModelTransport D D₁) (Q : ModelTransport D₁ E)
    (P' : ModelTransport D D₂) (Q' : ModelTransport D₂ E)
    (v : P.fixed.obj M ≅ M₁) (w : Q.fixed.obj M₁ ≅ N)
    (v' : P'.fixed.obj M ≅ M₂) (w' : Q'.fixed.obj M₂ ≅ N)
    (same : ∀ a : J, P.lift v a ⋙ Q.lift w a = P'.lift v' a ⋙ Q'.lift w' a) :
    P.strong v ≫ Q.strong w ≅ P'.strong v' ≫ Q'.strong w' :=
  Pseudofunctor.StrongTrans.isoMk
    (fun X => eqToIso (congrArg Functor.toCatHom (same X.as.unop))) (by
      intro X Y f
      simp [ModelTransport.strong, Strict.associator_eqToIso, -eqToHom_refl, -eqToIso_refl])

end NativeTheoryPullbacks

section Readout

variable {J : Type j} [Category.{jh} J]
variable {F F₁ F₂ G : TheorySemantics.{j,jh,m,h} J}
variable (D : PrimitiveTheoryMode F) (D₁ : PrimitiveTheoryMode F₁)
variable (D₂ : PrimitiveTheoryMode F₂) (E : PrimitiveTheoryMode G)

open Pseudofunctor.CoGrothendieck

private def readoutComposite (α₁ : F ⟶ F₁) (β₁ : F₁ ⟶ G) :
    mapChanges (map (α₁ ≫ β₁)) ≅ mapChanges (map α₁) ⋙ mapChanges (map β₁) :=
  mapChangesIso (mapCompIso α₁ β₁) ≪≫ mapChangesComp _ _

private def primitiveComposite (α₁ : F ⟶ F₁) (β₁ : F₁ ⟶ G) :
    D.transport D₁ α₁ ⋙ D₁.transport E β₁ ≅ D.transport E (α₁ ≫ β₁) := by
  let A := D.readout ⋙ mapChanges (map α₁)
  let Z := mapChanges (map β₁) ⋙ E.inverse
  have absorb : (A ⋙ (D₁.inverse ⋙ D₁.readout)) ⋙ Z ≅ (A ⋙ 𝟭 _) ⋙ Z :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft A D₁.equivalence.counitIso) Z
  exact absorb ≪≫ Functor.isoWhiskerRight (Functor.rightUnitor A) Z ≪≫
    Functor.isoWhiskerLeft D.readout
      (Functor.isoWhiskerRight (readoutComposite α₁ β₁).symm E.inverse)

/-- The mixed square in primitive comparisons is obtained from the actual
model modification using the same evaluation and recovery for every edge. -/
def primitiveMixedReadout (α : F ⟶ F₁) (β : F₁ ⟶ G) (α' : F ⟶ F₂) (β' : F₂ ⟶ G)
    (e : α ≫ β ≅ α' ≫ β') :
    D.transport D₁ α ⋙ D₁.transport E β ≅ D.transport D₂ α' ⋙ D₂.transport E β' :=
  primitiveComposite D D₁ E α β ≪≫
    Functor.isoWhiskerLeft D.readout (Functor.isoWhiskerRight
      (mapChangesIso (CoefficientTheoryFamily.totalModification e)) E.inverse) ≪≫
    (primitiveComposite D D₂ E α' β').symm

/-- The same cell acts vertexwise on every finite chain. -/
def nerveMixedReadout (α : F ⟶ F₁) (β : F₁ ⟶ G) (α' : F ⟶ F₂) (β' : F₂ ⟶ G)
    (e : α ≫ β ≅ α' ≫ β') (n : ℕ) :
    mapNerveLevel (map α) n ⋙ mapNerveLevel (map β) n ≅
      mapNerveLevel (map α') n ⋙ mapNerveLevel (map β') n :=
  (mapNerveLevelComp (map α) (map β) n).symm ≪≫
    (mapNerveLevelIso (mapCompIso α β) n).symm ≪≫
    mapNerveLevelIso (CoefficientTheoryFamily.totalModification e) n ≪≫
    mapNerveLevelIso (mapCompIso α' β') n ≪≫
    mapNerveLevelComp (map α') (map β') n

end Readout
end SHIGURE.SemanticChanges.OriginalPartII
