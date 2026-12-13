import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryRowTransport

/-! # Strict unit and composition of total restriction and whole changes

Strict Cat row maps are promoted using their proved naturality equalities.
The induced actual total functors inherit units and composition from
Mathlib's CoGrothendieck maps. The arrow-core operation has the same strict
equalities, read from its existing identity and composition isomorphisms.
-/

universe u v j h

noncomputable section

namespace SHIGURE.SemanticChanges.StrictSetRowTransport

open CategoryTheory Opposite
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J]

/-- Compare components and dependent naturality cells to check that promotion of strict Set rows
preserves units and composition in Setup 7.1. -/
private theorem strong_ext {F G : LocallyDiscrete Jᵒᵖ ⥤ᵖ Cat.{v,u}}
    {a b : F ⟶ G} (same : a.app = b.app)
    (cells : ∀ {i k} (v : i ⟶ k), HEq (a.naturality v) (b.naturality v)) :
    a = b := by
  rcases a with ⟨a, ca, an, ai, ac⟩
  rcases b with ⟨b, cb, bn, bi, bc⟩
  change a = b at same
  subst b
  have compare : @ca = @cb := by
    funext i k v
    exact eq_of_heq (cells v)
  subst cb
  rfl

/-- The identity Cat row gives the actual identity strong transformation. -/
theorem promote_id (F : Jᵒᵖ ⥤ Cat.{v,u}) :
    promote (𝟙 F) = 𝟙 F.toPseudoFunctor' := by
  refine strong_ext (by rfl) ?_
  intro i k v
  apply heq_of_eq
  apply Iso.ext
  change eqToHom ((𝟙 F : F ⟶ F).naturality v.as) =
    ((ρ_ (F.map v.as)) ≪≫ (λ_ (F.map v.as)).symm).hom
  simp only [Iso.trans_hom, Iso.symm_hom, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, eqToHom_trans]

/-- Composing the original naturality equalities is the actual strong composition. -/
theorem promote_comp {F G H : Jᵒᵖ ⥤ Cat.{v,u}} (a : F ⟶ G) (b : G ⟶ H) :
    promote (a ≫ b) = promote a ≫ promote b := by
  refine strong_ext (by rfl) ?_
  intro i k v
  apply heq_of_eq
  apply Iso.ext
  change eqToHom ((a ≫ b).naturality v.as) =
    (α_ (F.map v.as) (a.app k.as) (b.app k.as)).inv ≫
      eqToHom (a.naturality v.as) ▷ b.app k.as ≫
      (α_ (a.app i.as) (G.map v.as) (b.app k.as)).hom ≫
      a.app i.as ◁ eqToHom (b.naturality v.as) ≫
      (α_ (a.app i.as) (b.app i.as) (H.map v.as)).inv
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, eqToHom_trans]

/-- The original identity row transport induces the identity entire total functor. -/
theorem total_id (F : Jᵒᵖ ⥤ Cat.{v,u}) :
    total (𝟙 F) = 𝟭 (TotalCategory F.toPseudoFunctor') := by
  unfold total
  rw [promote_id, Pseudofunctor.CoGrothendieck.map_id_eq]

/-- Whole total functors compose exactly, retaining all transported states. -/
theorem total_comp {F G H : Jᵒᵖ ⥤ Cat.{v,u}} (a : F ⟶ G) (b : G ⟶ H) :
    total (a ≫ b) = total a ⋙ total b := by
  unfold total
  rw [promote_comp, Pseudofunctor.CoGrothendieck.map_comp_eq]

end SHIGURE.SemanticChanges.StrictSetRowTransport

namespace SHIGURE.SemanticChanges

open CategoryTheory Opposite

/-- The identity transport of the actual whole change groupoid is strict. -/
theorem mapChanges_id_eq (C : Type*) [Category* C] :
    mapChanges (𝟭 C) = 𝟭 (ChangeGroupoid C) := by
  refine CategoryTheory.Functor.ext_of_iso (mapChangesId C) (by rintro ⟨⟨X, Y, f⟩⟩; rfl) ?_
  rintro ⟨⟨X, Y, f⟩⟩
  apply CoreHom.ext
  apply Iso.ext
  apply Arrow.hom_ext <;> rfl

/-- Composition acts on the whole change groupoid, with its existing componentwise comparison. -/
theorem mapChanges_comp_eq {C E H : Type*} [Category* C] [Category* E] [Category* H]
    (F : C ⥤ E) (G : E ⥤ H) :
    mapChanges (F ⋙ G) = mapChanges F ⋙ mapChanges G := by
  refine CategoryTheory.Functor.ext_of_iso (mapChangesComp F G)
    (by rintro ⟨⟨X, Y, f⟩⟩; rfl) ?_
  rintro ⟨⟨X, Y, f⟩⟩
  apply CoreHom.ext
  apply Iso.ext
  apply Arrow.hom_ext <;> rfl

namespace StrictSetRowTransport

variable {J : Type j} [Category.{h} J]

/-- Strict Cat row diagrams act on the actual change groupoid with all arrows included. -/
def changeRows : (Jᵒᵖ ⥤ Cat.{v,u}) ⥤ Cat where
  obj F := Cat.of (ChangeGroupoid (TotalCategory F.toPseudoFunctor'))
  map a := (mapChanges (total a)).toCatHom
  map_id F := by
    apply Cat.ext
    change mapChanges (total (𝟙 F)) = 𝟭 _
    rw [total_id, mapChanges_id_eq]
  map_comp a b := by
    apply Cat.ext
    change mapChanges (total (a ≫ b)) = mapChanges (total a) ⋙ mapChanges (total b)
    rw [total_comp, mapChanges_comp_eq]

end StrictSetRowTransport
end SHIGURE.SemanticChanges
