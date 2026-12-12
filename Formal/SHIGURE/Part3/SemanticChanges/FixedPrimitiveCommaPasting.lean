import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaTransport

/-! # Pasting fixed-interpretation squares of Theorem 7.6

## Implementation notes

The endpoint natural isomorphisms from Setting 7.1 determine the comparison
of the two comma functors. Requiring equality of the functors would discard
the coefficient unit and tower isomorphisms. Only the two endpoint maps
must be invertible. The intervening state may be any model morphism.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.FixedPrimitiveChange
open CategoryTheory

variable {C D C' D' C'' D'' : Type*}
  [Category C] [Category D] [Category C'] [Category D'] [Category C''] [Category D'']
  {F : D ⥤ C} {G : D' ⥤ C'} {H : D'' ⥤ C''}

/-- Theorem 7.6. The two endpoint maps detect equality of transformations
even if the state is noninvertible. -/
theorem nativeComparison_ext {X : Type*} [Category* X] {P Q : X ⥤ Core (NativeComma G)}
    {a b : P ≅ Q}
    (left : ∀ x, (a.hom.app x).iso.hom.left = (b.hom.app x).iso.hom.left)
    (right : ∀ x, (a.hom.app x).iso.hom.right = (b.hom.app x).iso.hom.right) :
    a = b := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  exact Core.hom_ext (Comma.hom_ext _ _ (left x) (right x))

variable {L L' : C ⥤ C'} {R R' : D ⥤ D'} (χ : F ⋙ L ≅ R ⋙ G)
  (χ' : F ⋙ L' ≅ R' ⋙ G) (a : L ≅ L') (b : R ≅ R')

/-- Theorem 7.6. The original endpoint comparisons preserve each
transported state by naturality and the square from Setting 7.1. -/
theorem nativeTransport_square
    (comm : ∀ Y, a.hom.app (F.obj Y) ≫ χ'.hom.app Y =
      χ.hom.app Y ≫ G.map (b.hom.app Y)) (X : Core (NativeComma F)) :
    a.hom.app X.of.left ≫ ((nativeTransport L' R' χ').obj X).of.hom =
      ((nativeTransport L R χ).obj X).of.hom ≫ G.map (b.hom.app X.of.right) := by
  rw [nativeTransport_hom, nativeTransport_hom, ← Category.assoc, ← a.hom.naturality,
    Category.assoc, comm, Category.assoc]

/-- Theorem 7.6. Lift the endpoint comparison to all native squares at
the fixed interpretation. -/
def nativeTransportComparison
    (comm : ∀ Y, a.hom.app (F.obj Y) ≫ χ'.hom.app Y =
      χ.hom.app Y ≫ G.map (b.hom.app Y)) :
    nativeTransport L R χ ≅ nativeTransport L' R' χ' :=
  NatIso.ofComponents (fun X => Core.isoMk (Comma.isoMk (a.app X.of.left) (b.app X.of.right)
    (nativeTransport_square χ χ' a b comm X))) (by
      intro X Y f
      apply Core.hom_ext
      apply Comma.hom_ext
      · exact a.hom.naturality f.iso.hom.left
      · exact b.hom.naturality f.iso.hom.right)

/-- Theorem 7.6. Identity endpoint changes leave all original comparisons intact. -/
def nativeTransportUnit (F : D ⥤ C) :
    nativeTransport (𝟭 C) (𝟭 D) (Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm) ≅
      𝟭 (Core (NativeComma F)) :=
  NatIso.ofComponents (fun X => Core.isoMk (Comma.isoMk (Iso.refl X.of.left)
    (Iso.refl X.of.right) (by
      rw [nativeTransport_hom]
      change 𝟙 X.of.left ≫ X.of.hom = (X.of.hom ≫ 𝟙 _ ≫ 𝟙 _) ≫ F.map (𝟙 X.of.right)
      simp))) (by
        intro X Y f
        apply Core.hom_ext
        apply Comma.hom_ext
        · exact (Category.comp_id f.iso.hom.left).trans (Category.id_comp _).symm
        · exact (Category.comp_id f.iso.hom.right).trans (Category.id_comp _).symm)

variable {M : C' ⥤ C''} {S : D' ⥤ D''} (ψ : G ⋙ M ≅ S ⋙ H)

/-- Theorem 7.6. Apply the second change to the first pullback cell
before using the second pullback cell. -/
def pastePullback : F ⋙ (L ⋙ M) ≅ (R ⋙ S) ⋙ H :=
  (Functor.associator F L M).symm ≪≫ Functor.isoWhiskerRight χ M ≪≫
    Functor.associator R G M ≪≫ Functor.isoWhiskerLeft R ψ ≪≫ (Functor.associator R S H).symm

/-- Theorem 7.6. Two actual comma maps agree with the pasted pullback
on every state and both original comparison maps. -/
def nativeTransportComposite :
    nativeTransport L R χ ⋙ nativeTransport M S ψ ≅
      nativeTransport (L ⋙ M) (R ⋙ S) (pastePullback χ ψ) :=
  NatIso.ofComponents (fun X => Core.isoMk (Comma.isoMk (Iso.refl (M.obj (L.obj X.of.left)))
    (Iso.refl (S.obj (R.obj X.of.right))) (by
      simp only [Functor.comp_obj, nativeTransport_hom, pastePullback, Iso.trans_hom,
        Iso.symm_hom, NatTrans.comp_app, Functor.associator_inv_app,
        Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
        Functor.whiskerRight_app, Functor.whiskerLeft_app, Iso.refl_hom, Functor.id_map,
        Functor.comp_map, Functor.map_comp, Category.id_comp, Category.comp_id,
        Category.assoc]
      erw [H.map_id, Category.comp_id, Category.id_comp]
      rfl))) (by
        intro X Y f
        apply Core.hom_ext
        apply Comma.hom_ext
        · exact (Category.comp_id (M.map (L.map f.iso.hom.left))).trans (Category.id_comp _).symm
        · exact (Category.comp_id (S.map (R.map f.iso.hom.right))).trans (Category.id_comp _).symm)

/-- Theorem 7.6. Compare two successive changes to the direct change
using the given coefficient tower at the two independent endpoints. -/
def nativeTransportTower {N : C ⥤ C''} {T : D ⥤ D''}
    (ω : F ⋙ N ≅ T ⋙ H) (a : L ⋙ M ≅ N) (b : R ⋙ S ≅ T)
    (comm : ∀ Y, a.hom.app (F.obj Y) ≫ ω.hom.app Y =
      M.map (χ.hom.app Y) ≫ ψ.hom.app (R.obj Y) ≫ H.map (b.hom.app Y)) :
    nativeTransport L R χ ⋙ nativeTransport M S ψ ≅ nativeTransport N T ω :=
  nativeTransportComposite χ ψ ≪≫ nativeTransportComparison (pastePullback χ ψ) ω a b (by
    intro Y
    simpa [pastePullback] using comm Y)

/-- Theorem 7.6. Restrict then change coefficients, or change coefficients
then restrict. Here the intermediate categories may be different. -/
def nativeTransportMixed {C₁ D₁ : Type*} [Category C₁] [Category D₁]
    {G₁ : D₁ ⥤ C₁} {L₁ : C ⥤ C₁} {R₁ : D ⥤ D₁} {M₁ : C₁ ⥤ C''} {S₁ : D₁ ⥤ D''}
    (χ₁ : F ⋙ L₁ ≅ R₁ ⋙ G₁) (ψ₁ : G₁ ⋙ M₁ ≅ S₁ ⋙ H)
    (a : L ⋙ M ≅ L₁ ⋙ M₁) (b : R ⋙ S ≅ R₁ ⋙ S₁)
    (comm : ∀ Y, a.hom.app (F.obj Y) ≫ M₁.map (χ₁.hom.app Y) ≫ ψ₁.hom.app (R₁.obj Y) =
      M.map (χ.hom.app Y) ≫ ψ.hom.app (R.obj Y) ≫ H.map (b.hom.app Y)) :
    nativeTransport L R χ ⋙ nativeTransport M S ψ ≅ nativeTransport L₁ R₁ χ₁ ⋙ nativeTransport M₁ S₁ ψ₁ :=
  nativeTransportTower χ ψ (pastePullback χ₁ ψ₁) a b (by
    intro Y
    simpa [pastePullback] using comm Y) ≪≫ (nativeTransportComposite χ₁ ψ₁).symm

/-- Theorem 7.6. The compositor compares states using the original two
endpoint comparisons of Setting 7.1. These projections determine it by
nativeComparison_ext. -/
theorem nativeTransportTower_components {N : C ⥤ C''} {T : D ⥤ D''}
    (ω : F ⋙ N ≅ T ⋙ H) (e : L ⋙ M ≅ N) (d : R ⋙ S ≅ T)
    (comm : ∀ Y, e.hom.app (F.obj Y) ≫ ω.hom.app Y =
      M.map (χ.hom.app Y) ≫ ψ.hom.app (R.obj Y) ≫ H.map (d.hom.app Y))
    (X : Core (NativeComma F)) :
    let t := ((nativeTransportTower χ ψ ω e d comm).hom.app X).iso.hom
    t.left = e.hom.app X.of.left ∧ t.right = d.hom.app X.of.right :=
  ⟨Category.id_comp _, Category.id_comp _⟩

end SHIGURE.SemanticChanges.FixedPrimitiveChange
