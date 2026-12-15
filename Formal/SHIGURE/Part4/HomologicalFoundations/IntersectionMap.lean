import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionPair

/-!
# Maps of the diagonal and difference sequence (Appendix C.8, Proposition C.10)

Implementation notes. A linear map preserving the two submodules induces
quotient maps on all three terms. Bundling both squares as a morphism of
short complexes lets us apply `DerivedTensor.connecting_natural` directly.
Separate quotient maps alone would leave those squares to be reconstructed
when passing to Tor.
-/

noncomputable section
namespace SHIGURE.Intersection
open CategoryTheory

universe u
variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  {N : Type u} [AddCommGroup N] [Module R N]
  (U V : Submodule R M) (U' V' : Submodule R N) (f : M →ₗ[R] N)

/-- The two preservation conditions of C.10 also give a map on the quotient by the sum. -/
theorem sup_le_comap_sup (hu : U ≤ U'.comap f) (hv : V ≤ V'.comap f) :
    U ⊔ V ≤ (U' ⊔ V' : Submodule R N).comap f :=
  sup_le (hu.trans (Submodule.comap_mono le_sup_left))
    (hv.trans (Submodule.comap_mono le_sup_right))

variable (hu : U ≤ U'.comap f) (hv : V ≤ V'.comap f)

/-- The left square of C.10 commutes on all classes modulo the intersection. -/
theorem diagonal_natural (z : M ⧸ (U ⊓ V)) :
    diagonal U' V' ((U ⊓ V : Submodule R M).mapQ (U' ⊓ V') f (inf_le_inf hu hv) z) =
      ((U.mapQ U' f hu).prodMap (V.mapQ V' f hv)) (diagonal U V z) := by
  obtain ⟨x, rfl⟩ := (U ⊓ V : Submodule R M).mkQ_surjective z
  rfl

/-- The right square of C.10 commutes because the map preserves differences. -/
theorem difference_natural (z : (M ⧸ U) × (M ⧸ V)) :
    difference U' V' (((U.mapQ U' f hu).prodMap (V.mapQ V' f hv)) z) =
      (U ⊔ V : Submodule R M).mapQ (U' ⊔ V') f (sup_le_comap_sup U V U' V' f hu hv)
        (difference U V z) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨x, rfl⟩ := U.mkQ_surjective a
  obtain ⟨y, rfl⟩ := V.mkQ_surjective b
  rw [difference_mk U V x y]
  change difference U' V' (U'.mkQ (f x), V'.mkQ (f y)) =
    (U' ⊔ V' : Submodule R N).mkQ (f (x - y))
  rw [difference_mk, map_sub f]

/-- The morphism of C.10 coefficient sequences induced by a map preserving both submodules. -/
def pairMap : pair U V ⟶ pair U' V' where
  τ₁ := ModuleCat.ofHom ((U ⊓ V : Submodule R M).mapQ (U' ⊓ V') f (inf_le_inf hu hv))
  τ₂ := ModuleCat.ofHom ((U.mapQ U' f hu).prodMap (V.mapQ V' f hv))
  τ₃ := ModuleCat.ofHom ((U ⊔ V : Submodule R M).mapQ (U' ⊔ V') f
    (sup_le_comap_sup U V U' V' f hu hv))
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact diagonal_natural U V U' V' f hu hv
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact difference_natural U V U' V' f hu hv

/-- The first component of `pairMap` on representatives, for the tensor comparison in C.10. -/
theorem pairMap_τ₁_mk (m : M) :
    (pairMap U V U' V' f hu hv).τ₁.hom ((U ⊓ V : Submodule R M).mkQ m) =
      (U' ⊓ V' : Submodule R N).mkQ (f m) := rfl

/-- Short exactness in C.10 reduces equality of maps to pairs of representatives in B. -/
theorem pair_hom_ext (a b : pair U V ⟶ pair U' V')
    (h : ∀ x y : M, a.τ₂.hom (U.mkQ x, V.mkQ y) = b.τ₂.hom (U.mkQ x, V.mkQ y)) :
    a = b := by
  have h₂ : a.τ₂ = b.τ₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨p, q⟩
    obtain ⟨x, rfl⟩ := U.mkQ_surjective p
    obtain ⟨y, rfl⟩ := V.mkQ_surjective q
    exact h x y
  haveI : Mono (pair U' V').f := (pair_shortExact U' V').mono_f
  haveI : Epi (pair U V).g := (pair_shortExact U V).epi_g
  refine ShortComplex.hom_ext a b ?_ h₂ ?_
  · rw [← cancel_mono (pair U' V').f, a.comm₁₂, b.comm₁₂, h₂]
  · rw [← cancel_epi (pair U V).g, ← a.comm₂₃, ← b.comm₂₃, h₂]

/-- Identity law for the coefficient sequence in C.10. -/
theorem pairMap_id :
    pairMap U V U V LinearMap.id le_rfl le_rfl = 𝟙 (pair U V) :=
  pair_hom_ext U V U V _ _ fun _ _ => rfl

/-- Composition law for successive submodule-preserving maps in C.10. -/
theorem pairMap_comp {P : Type u} [AddCommGroup P] [Module R P] (U'' V'' : Submodule R P)
    (g : N →ₗ[R] P) (hu' : U' ≤ U''.comap g) (hv' : V' ≤ V''.comap g) :
    pairMap U V U'' V'' (g.comp f) (hu.trans (Submodule.comap_mono hu'))
        (hv.trans (Submodule.comap_mono hv')) =
      pairMap U V U' V' f hu hv ≫ pairMap U' V' U'' V'' g hu' hv' :=
  pair_hom_ext U V U'' V'' _ _ fun _ _ => rfl

end SHIGURE.Intersection
