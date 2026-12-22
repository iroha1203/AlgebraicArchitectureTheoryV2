import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelFactors
import Formal.SHIGURE.Part2.MinimalScheme.AffineComparison

/-!
# The actual image on a split affine chart

For Theorem 23.10 we have a matrix factorization on sections of a pair
of fixed free sheaves. Its split maps give corresponding maps of sheaves
on the affine chart. We compare their intermediate sheaf with the
restriction of the original categorical image.

## Implementation notes

Only the two ambient sheaves need be quasi-coherent in this comparison.
No quasi-coherence, rank, or splitting hypothesis is made on the image.
The affine comparison is the counit of the tilde and sections adjunction.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.SchemeDescent

noncomputable section

universe u v

/-- A split factorization identifies the middle object of any epi-mono factorization
and supplies genuine sections and retractions of its two arrows. -/
private theorem compare_split_factors {C : Type u} [Category.{v} C] [Abelian C]
    {P Q E V : C} (r : P ⟶ E) (o : E ⟶ Q) [Epi r] [Mono o]
    (a : P ⟶ V) (b : V ⟶ Q) (s : V ⟶ P) (t : Q ⟶ V)
    (hs : s ≫ a = 𝟙 _) (ht : b ≫ t = 𝟙 _) (hf : a ≫ b = r ≫ o) :
    Nonempty (V ≅ E) ∧ (∃ l, l ≫ r = 𝟙 E) ∧ (∃ k, o ≫ k = 𝟙 E) := by
  letI : Epi a := epi_of_epi_fac hs
  letI : Mono b := mono_of_mono_fac ht
  obtain ⟨e, he, ho⟩ := compare_image_factors a b r o hf
  refine ⟨⟨e⟩, ⟨e.inv ≫ s, ?_⟩, ⟨t ≫ e.hom, ?_⟩⟩
  · rw [← he, Category.assoc, ← Category.assoc s, hs, Category.id_comp, Iso.inv_hom_id]
  · apply (cancel_epi e.hom).1
    rw [← Category.assoc, ho, ← Category.assoc, ht, Category.id_comp, Category.comp_id]

variable {X Y : Scheme.{u}} {M N : X.Modules}

/-- Restricting along an open immersion preserves monomorphisms, since the
section modules of a restriction are obtained by restriction of scalars. -/
theorem mono_restrict_open (i : Y ⟶ X) [IsOpenImmersion i] (f : M ⟶ N) [Mono f] :
    Mono ((Scheme.Modules.restrictFunctor i).map f) := by
  constructor
  intro P a b h
  apply Scheme.Modules.hom_ext
  intro U
  let G := Scheme.Modules.toPresheafOfModules X ⋙
    PresheafOfModules.evaluation X.ringCatSheaf.val (op (i ''ᵁ U)) ⋙
    ModuleCat.restrictScalars (i.appIso U).inv.hom
  letI : Mono (G.map f) := G.map_mono _
  have he : a.val.app (op U) = b.val.app (op U) := by
    apply (cancel_mono (G.map f)).1
    exact congrArg (fun k => k.val.app (op U)) h
  exact congrArg ((forget₂ (ModuleCat Γ(Y, U)) Ab).map) he

/-- The canonical affine comparison from the tilde of the actual section module
to the restriction of a quasi-coherent sheaf. -/
def affineSectionsTildeIso (M : X.Modules) (hM : IsQuasiCoherentModule M) (U : X.affineOpens) :
    (tilde.functor Γ(X, U.1)).obj (M.val.obj (op U.1)) ≅
      (Scheme.Modules.restrictFunctor U.property.fromSpec).obj M := by
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  letI : IsIso (F.obj M).fromTildeΓ := isIso_fromTildeΓ_iff.mpr (hM U)
  exact (tilde.functor Γ(X, U.1)).mapIso (affineModuleSectionsIso U.property M).symm ≪≫
    asIso (F.obj M).fromTildeΓ

/-- The same comparison transports the actual affine section map. -/
@[reassoc] theorem affineSectionsTildeIso_naturality (f : M ⟶ N)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) (U : X.affineOpens) :
    (tilde.functor Γ(X, U.1)).map (f.val.app (op U.1)) ≫ (affineSectionsTildeIso N hN U).hom =
      (affineSectionsTildeIso M hM U).hom ≫
        (Scheme.Modules.restrictFunctor U.property.fromSpec).map f := by
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  let T := tilde.functor Γ(X, U.1)
  let G := moduleSpecΓFunctor (R := Γ(X, U.1))
  let a := affineModuleSectionsIso U.property M
  let b := affineModuleSectionsIso U.property N
  have hc : T.map (G.map (F.map f)) ≫ (F.obj N).fromTildeΓ =
      (F.obj M).fromTildeΓ ≫ F.map f :=
    Scheme.Modules.fromTildeΓNatTrans.naturality _
  have he : f.val.app (op U.1) ≫ b.inv = a.inv ≫ G.map (F.map f) := by
    apply (cancel_epi a.hom).1
    apply (cancel_mono b.hom).1
    rw [Iso.hom_inv_id_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (affineModuleSectionsIso_naturality U.property f).symm
  change T.map _ ≫ T.map b.inv ≫ (F.obj N).fromTildeΓ =
    (T.map a.inv ≫ (F.obj M).fromTildeΓ) ≫ F.map f
  rw [← T.map_comp_assoc, he, T.map_comp, Category.assoc, hc, Category.assoc]

/-- A split factorization on affine sections supplies a presentation of the
actual image, a local section of its quotient and a retraction of its inclusion. -/
theorem affine_image_of_split (f : M ⟶ N) (hM : IsQuasiCoherentModule M)
    (hN : IsQuasiCoherentModule N) (U : X.affineOpens) (V : ModuleCat.{u} Γ(X, U.1))
    (a : M.val.obj (op U.1) ⟶ V) (b : V ⟶ N.val.obj (op U.1))
    (s : V ⟶ M.val.obj (op U.1)) (t : N.val.obj (op U.1) ⟶ V)
    (hs : s ≫ a = 𝟙 _) (ht : b ≫ t = 𝟙 _) (hf : a ≫ b = f.val.app (op U.1)) :
    let F := Scheme.Modules.restrictFunctor U.property.fromSpec
    Nonempty ((tilde.functor Γ(X, U.1)).obj V ≅ F.obj (image f)) ∧
      (∃ l, l ≫ F.map (factorThruImage f) = 𝟙 _) ∧
      (∃ k, F.map (image.ι f) ≫ k = 𝟙 _) := by
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  let T := tilde.functor Γ(X, U.1)
  let α := affineSectionsTildeIso M hM U
  let β := affineSectionsTildeIso N hN U
  letI : Epi (F.map (factorThruImage f)) := F.map_epi _
  letI : Mono (F.map (image.ι f)) := mono_restrict_open _ _
  refine compare_split_factors (F.map (factorThruImage f)) (F.map (image.ι f))
    (α.inv ≫ T.map a) (T.map b ≫ β.hom) (T.map s ≫ α.hom) (β.inv ≫ T.map t) ?_ ?_ ?_
  · rw [Category.assoc, Iso.hom_inv_id_assoc, ← T.map_comp, hs, T.map_id]
  · rw [Category.assoc, Iso.hom_inv_id_assoc, ← T.map_comp, ht, T.map_id]
  · rw [Category.assoc, ← T.map_comp_assoc, hf, ← F.map_comp, image.fac]
    have h : T.map (f.val.app (op U.1)) ≫ β.hom = α.hom ≫ F.map f :=
      affineSectionsTildeIso_naturality f hM hN U
    rw [h, Iso.inv_hom_id_assoc]

end

end SHIGURE.MinimalScheme
