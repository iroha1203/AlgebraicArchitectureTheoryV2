import Formal.SHIGURE.Part4.HomologicalFoundations.TorLow

/-!
# The diagonal and difference sequence (Appendix C.8, Proposition C.10)

Implementation notes. All three terms are the indicated quotients or
products of quotients. The maps are defined on representatives, allowing
the comparison with tensor images even without flatness.
-/

noncomputable section
namespace SHIGURE.Intersection
open CategoryTheory

universe u
variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  (U V : Submodule R M)

/-- Diagonal into the two quotients, Proposition C.10. -/
def diagonal : (M ⧸ (U ⊓ V)) →ₗ[R] (M ⧸ U) × (M ⧸ V) :=
  ((U ⊓ V : Submodule R M).mapQ U LinearMap.id inf_le_left).prod
    ((U ⊓ V : Submodule R M).mapQ V LinearMap.id inf_le_right)

/-- Difference modulo the sum of the submodules. -/
def difference : (M ⧸ U) × (M ⧸ V) →ₗ[R] (M ⧸ (U ⊔ V)) :=
  (U.mapQ (U ⊔ V) LinearMap.id le_sup_left).comp (LinearMap.fst _ _ _) -
    (V.mapQ (U ⊔ V) LinearMap.id le_sup_right).comp (LinearMap.snd _ _ _)

/-- Diagonal on representatives in C.10. -/
theorem diagonal_mk (m : M) :
    diagonal U V ((U ⊓ V : Submodule R M).mkQ m) = (U.mkQ m, V.mkQ m) := rfl

/-- Difference of representatives in C.10. -/
theorem difference_mk (x y : M) :
    difference U V (U.mkQ x, V.mkQ y) = (U ⊔ V : Submodule R M).mkQ (x-y) :=
  (map_sub (U ⊔ V : Submodule R M).mkQ x y).symm

/-- The diagonal is injective before base change. -/
theorem diagonal_injective : Function.Injective (diagonal U V) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨x, rfl⟩ := (U ⊓ V : Submodule R M).mkQ_surjective z
  rw [diagonal_mk]
  simp [Prod.mk_eq_zero]

/-- The difference map is always surjective. -/
theorem difference_surjective : Function.Surjective (difference U V) := by
  intro z
  obtain ⟨x, rfl⟩ := (U ⊔ V : Submodule R M).mkQ_surjective z
  exact ⟨(U.mkQ x, V.mkQ 0), by rw [difference_mk, sub_zero]⟩

/-- Lift a pair with equal images modulo U+V to a common representative. -/
theorem pair_exact : Function.Exact (diagonal U V) (difference U V) := by
  rintro ⟨a, b⟩
  constructor
  · obtain ⟨x, rfl⟩ := U.mkQ_surjective a
    obtain ⟨y, rfl⟩ := V.mkQ_surjective b
    rw [difference_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    intro h
    obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp h
    refine ⟨(U ⊓ V : Submodule R M).mkQ (x-u), ?_⟩
    have e : x-u = y+v := by rw [eq_sub_iff_add_eq] at he; rw [← he]; abel
    rw [diagonal_mk]
    apply Prod.ext
    · change U.mkQ (x-u) = U.mkQ x
      rw [map_sub, show U.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero U).mpr hu, sub_zero]
    · change V.mkQ (x-u) = V.mkQ y
      rw [e, map_add, show V.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero V).mpr hv, add_zero]
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := (U ⊓ V : Submodule R M).mkQ_surjective z
    rw [← hz, diagonal_mk, difference_mk, sub_self, map_zero]

/-- The actual coefficient sequence to which the Tor boundary is applied. -/
def pair : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom (diagonal U V)) (ModuleCat.ofHom (difference U V))
    (ModuleCat.hom_ext (DFunLike.ext _ _ (pair_exact U V).apply_apply_eq_zero))

/-- The coefficient sequence of C.10 is short exact. -/
theorem pair_shortExact : (pair U V).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (pair_exact U V)
  mono_f := (ModuleCat.mono_iff_injective _).mpr (diagonal_injective U V)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (difference_surjective U V)

end SHIGURE.Intersection
