import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveMixedPasting

/-! # Strict model actions on a fixed comparison presentation

## Implementation notes

The Set and Copying restrictions are equal as whole model functors.
Their lifted actions on primitive comparisons use evaluation equivalences
whose unit and counit are isomorphisms. Theorem 7.6 therefore compares
the lifted routes by natural isomorphisms.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.FixedPrimitiveChange
open CategoryTheory EvaluatedTransport

/-- Theorem 7.6. The fixed Set and Copying forgetful functors both
detect equality of whole actions. Only faithfulness and object injectivity
are needed. -/
theorem reflectFixedActions {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z]
    (U : Y ⥤ Z) [U.Faithful] (inj : Function.Injective U.obj)
    {L M : X ⥤ Y} (same : L ⋙ U = M ⋙ U) : L = M := by
  refine CategoryTheory.Functor.ext (fun a => inj (Functor.congr_obj same a)) ?_
  intro a b f
  apply U.map_injective
  simpa only [Functor.map_comp, eqToHom_map] using Functor.congr_hom same f

variable {C D C' D' C'' D'' : Type*}
  [Category C] [Category D] [Category C'] [Category D'] [Category C''] [Category D'']
  {F : D ⥤ C} {G : D' ⥤ C'} {H : D'' ⥤ C''}
  {L : C ⥤ C'} {R : D ⥤ D'} {M : C' ⥤ C''} {S : D' ⥤ D''} {N : C ⥤ C''} {T : D ⥤ D''}

/-- Theorem 7.6. The identity comparison for a strict action follows
from the existing unit equalities at the two original endpoints. -/
def nativeTransportUnitOfEq {I : C ⥤ C} {J : D ⥤ D}
    (χ : F ⋙ I = J ⋙ F) (a : I = 𝟭 _) (b : J = 𝟭 _) :
    nativeTransport I J (eqToIso χ) ≅ 𝟭 _ := by
  subst I
  subst J
  have e : eqToIso χ = Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm := by
    apply Iso.ext
    apply NatTrans.ext
    funext X
    simp
  rw [e]
  exact nativeTransportUnit F

/-- Theorem 7.6. Strict endpoint compositions supply the entire tower
on all comparison squares through equality transport. -/
def nativeTransportTowerOfEq (χ : F ⋙ L = R ⋙ G) (ψ : G ⋙ M = S ⋙ H)
    (ω : F ⋙ N = T ⋙ H) (a : L ⋙ M = N) (b : R ⋙ S = T) :
    nativeTransport L R (eqToIso χ) ⋙ nativeTransport M S (eqToIso ψ) ≅
      nativeTransport N T (eqToIso ω) :=
  nativeTransportTower (eqToIso χ) (eqToIso ψ) (eqToIso ω) (eqToIso a) (eqToIso b) (by
    intro Y
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans])

variable {A A' A'' : Type*} [Category* A] [Category* A'] [Category* A'']
  (E : A ≌ Core (NativeComma F)) (E' : A' ≌ Core (NativeComma G)) (E'' : A'' ≌ Core (NativeComma H))

/-- Theorem 7.6. Read the identity action through the same original presentation. -/
def presentUnitOfEq {I : C ⥤ C} {J : D ⥤ D}
    (χ : F ⋙ I = J ⋙ F) (a : I = 𝟭 _) (b : J = 𝟭 _) :
    presentTransport E E (nativeTransport I J (eqToIso χ)) ≅ 𝟭 _ :=
  lift (Functor.FullyFaithful.ofFullyFaithful E.functor)
    (presentTransportEvaluation E E _) (unit E.functor) (nativeTransportUnitOfEq χ a b)

/-- Theorem 7.6. Lift the composed restriction along both endpoint equalities. -/
def presentTowerOfEq (χ : F ⋙ L = R ⋙ G) (ψ : G ⋙ M = S ⋙ H)
    (ω : F ⋙ N = T ⋙ H) (a : L ⋙ M = N) (b : R ⋙ S = T) :
    presentTransport E E' (nativeTransport L R (eqToIso χ)) ⋙
        presentTransport E' E'' (nativeTransport M S (eqToIso ψ)) ≅
      presentTransport E E'' (nativeTransport N T (eqToIso ω)) :=
  lift (Functor.FullyFaithful.ofFullyFaithful E''.functor)
    (paste (presentTransportEvaluation E E' _) (presentTransportEvaluation E' E'' _))
    (presentTransportEvaluation E E'' _) (nativeTransportTowerOfEq χ ψ ω a b)

end SHIGURE.SemanticChanges.FixedPrimitiveChange
