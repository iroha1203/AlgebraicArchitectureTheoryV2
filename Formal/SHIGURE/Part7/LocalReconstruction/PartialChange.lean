import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleChange

/-! # Changing partial value tables on image submodules

## Implementation notes

A pair is observed when a single element of the extended domain produces
both coordinates. The admissibility test makes the value independent of
the witness. The input and output modules may use different presentations.
-/

universe u

namespace SHIGURE.Reconstruction.PartialTables

open scoped TensorProduct

noncomputable section

variable {R M N : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (S : Type u) [CommRing S] [Algebra R S]
  {X Y : Type u} [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]

variable (F : PartialTables R M N)

/-- Extend the original output, with no extension of its domain to all of M. -/
def output (d : S ⊗[R] N ≃ₗ[S] Y) : S ⊗[R] F.domain.native →ₗ[S] Y :=
  d.toLinearMap.comp (F.value.baseChange S)

/-- Both the input and value of each transported test come from one tensor. -/
def change (e : S ⊗[R] M ≃ₗ[S] X) (d : S ⊗[R] N ≃ₗ[S] Y)
    (h : F.domain.Admits S) : PartialTables S X Y where
  domain := F.domain.change S e
  graph := Tables.read fun p =>
    ∃ z, F.domain.embed S e z = p.1 ∧ F.output S d z = p.2
  defined x := by
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨F.output S d z, z, hz, rfl⟩
    · rintro ⟨_, z, hz, _⟩
      exact ⟨z, hz⟩
  unique := by
    rintro x y y' ⟨z, hx, hy⟩ ⟨w, hx', hy'⟩
    have i : Function.Injective (F.domain.embed S e) := e.injective.comp h
    exact hy.symm.trans ((congrArg (F.output S d) (i (hx.trans hx'.symm))).trans hy')
  add := by
    rintro x x' y y' ⟨a, ha, ka⟩ ⟨b, hb, kb⟩
    exact ⟨a + b, (map_add (F.domain.embed S e) a b).trans (congrArg₂ (· + ·) ha hb),
      (map_add (F.output S d) a b).trans (congrArg₂ (· + ·) ka kb)⟩
  smul r := by
    rintro x y ⟨a, ha, ka⟩
    exact ⟨r • a, (map_smul (F.domain.embed S e) r a).trans (congrArg (r • ·) ha),
      (map_smul (F.output S d) r a).trans (congrArg (r • ·) ka)⟩

variable (e : S ⊗[R] M ≃ₗ[S] X) (d : S ⊗[R] N ≃ₗ[S] Y) (h : F.domain.Admits S)

/-- Test pairs are computed from the full input and output tensor maps. -/
theorem change_iff (x : X) (y : Y) :
    (F.change S e d h).graph.value (x, y) ↔
      ∃ z, F.domain.embed S e z = x ∧ F.output S d z = y := Iff.rfl

/-- The changed partial value is the scalar extension of the original
map in the actual identified domain. -/
theorem value_change (z : S ⊗[R] F.domain.native) :
    (F.change S e d h).value (F.domain.domainEquiv S e h z) = F.output S d z :=
  (F.change S e d h).unique ((F.change S e d h).graph_value (F.domain.domainEquiv S e h z))
    ⟨z, rfl, rfl⟩

/-- The original defined pairs occur in all changed graphs as unit tensors. -/
theorem change_unit (x : F.domain.native) :
    (F.change S e d h).graph.value (e (1 ⊗ₜ[R] x.val), d (1 ⊗ₜ[R] F.value x)) :=
  ⟨1 ⊗ₜ[R] x, rfl, rfl⟩

variable {F}
  {M' N' X' Y' : Type u} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  [AddCommGroup X'] [Module S X'] [AddCommGroup Y'] [Module S Y']
  {G : PartialTables R M' N'} {f : M →ₗ[R] M'} {g : N →ₗ[R] N'}
  (e' : S ⊗[R] M' ≃ₗ[S] X') (d' : S ⊗[R] N' ≃ₗ[S] Y')

/-- Transport of all comparisons commutes with the changed partial values. -/
theorem Preserves.output (k : F.Preserves G f g) (z : S ⊗[R] F.domain.native) :
    DomainTables.transport S d d' g (F.output S d z) =
      G.output S d' (k.sends.factor.baseChange S z) := by
  have a : g.comp F.value = G.value.comp k.sends.factor := LinearMap.ext k.value
  change DomainTables.transport S d d' g (d (F.value.baseChange S z)) =
    d' (G.value.baseChange S (k.sends.factor.baseChange S z))
  rw [DomainTables.transport_apply]
  apply congrArg d'
  have b := congrArg (fun l : F.domain.native →ₗ[R] N' => l.baseChange S) a
  simp only [LinearMap.baseChange_comp] at b
  exact DFunLike.congr_fun b z

/-- Every preserving comparison stays preserving after extension to these images. -/
theorem Preserves.change (k : F.Preserves G f g) (hG : G.domain.Admits S) :
    (F.change S e d h).Preserves (G.change S e' d' hG)
      (DomainTables.transport S e e' f) (DomainTables.transport S d d' g) := by
  intro x y t
  obtain ⟨z, rfl, rfl⟩ := (F.change_iff S e d h _ _).mp t
  exact (G.change_iff S e' d' hG _ _).mpr
    ⟨k.sends.factor.baseChange S z, (k.sends.embed S e e' z).symm, (k.output S d d' z).symm⟩

end

end SHIGURE.Reconstruction.PartialTables
