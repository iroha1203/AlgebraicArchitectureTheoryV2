import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleFlat

/-! # Unit and iterated change of a domain and its graph

## Implementation notes

Use the coefficient comparisons on the actual modules from Part 2.
For an input or output written in arbitrary coordinates we first undo
the chosen presentations, collapse the two tensors, and apply the direct
presentation. The same construction for the domain uses its isomorphism
with the image of the extended inclusion.
-/

universe u

namespace SHIGURE.Reconstruction

open TensorRealization
open scoped TensorProduct

noncomputable section

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  {S T : Type u} [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

namespace DomainTables

/-- The change along the identity, with arbitrary coordinates for the input. -/
def unit {A : Type u} [AddCommGroup A] [Module R A] (e : R ⊗[R] M ≃ₗ[R] A) :
    A ≃ₗ[R] M :=
  e.symm.trans scalarUnit

variable {X : Type u} [AddCommGroup X] [Module S X]
  {U V : Type u} [AddCommGroup U] [Module T U] [AddCommGroup V] [Module T V]

/-- Collapse the first presentation in an iterated extension. -/
def collapse (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (e : S ⊗[R] M ≃ₗ[S] X) : T ⊗[S] X ≃ₗ[T] T ⊗[R] M :=
  (e.symm.baseChange S T _ _).trans scalarTower

/-- Collapsing a pure tensor multiplies its coefficients before returning to the first base. -/
theorem collapse_tmul (e : S ⊗[R] M ≃ₗ[S] X) (t : T) (s : S) (m : M) :
    collapse T e (t ⊗ₜ[S] e (s ⊗ₜ[R] m)) = (s • t) ⊗ₜ[R] m := by
  rw [collapse, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.symm_apply_apply, scalarTower_tmul]

/-- The comparison uses all three prescribed presentations. -/
def tower (e : S ⊗[R] M ≃ₗ[S] X) (i : T ⊗[S] X ≃ₗ[T] U)
    (j : T ⊗[R] M ≃ₗ[T] V) : U ≃ₗ[T] V :=
  i.symm.trans ((collapse T e).trans j)

/-- The unit comparison removes the chosen presentation. -/
theorem unit_apply {A : Type u} [AddCommGroup A] [Module R A]
    (e : R ⊗[R] M ≃ₗ[R] A) (x : R ⊗[R] M) :
    unit e (e x) = scalarUnit x :=
  congrArg scalarUnit (e.symm_apply_apply x)

/-- The tower comparison removes the second chosen presentation. -/
theorem tower_apply (e : S ⊗[R] M ≃ₗ[S] X) (i : T ⊗[S] X ≃ₗ[T] U)
    (j : T ⊗[R] M ≃ₗ[T] V) (x : T ⊗[S] X) :
    tower e i j (i x) = j (collapse T e x) :=
  congrArg (j ∘ collapse T e) (i.symm_apply_apply x)

/-- Naturality after arbitrary changes of the intermediate module coordinates. -/
theorem collapse_natural {N Y : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup Y] [Module S Y] (e : S ⊗[R] M ≃ₗ[S] X) (d : S ⊗[R] N ≃ₗ[S] Y)
    (f : M →ₗ[R] N) (g : X →ₗ[S] Y) (h : ∀ x, g (e x) = d (f.baseChange S x))
    (z : T ⊗[S] X) :
    collapse T d (g.baseChange T z) = f.baseChange T (collapse T e z) := by
  have k : d.symm.toLinearMap.comp g = (f.baseChange S).comp e.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := e.surjective x
    change d.symm (g (e w)) = f.baseChange S (e.symm (e w))
    rw [h, d.symm_apply_apply, e.symm_apply_apply]
  have p := congrArg (fun l : X →ₗ[S] S ⊗[R] N => l.baseChange T) k
  simp only [LinearMap.baseChange_comp] at p
  exact (congrArg (scalarTower (k := R) (R := S) (S := T)) (DFunLike.congr_fun p z)).trans
    (DFunLike.congr_fun (scalarTower_natural (R := S) (S := T) f)
      (e.symm.toLinearMap.baseChange T z))

variable (D : DomainTables R M) (e : S ⊗[R] M ≃ₗ[S] X) (h : D.Admits S)

/-- Both ways around the tower agree on every included tensor. -/
theorem collapse_input (z : T ⊗[S] (D.change S e).native) :
    collapse T e ((D.change S e).native.subtype.baseChange T z) =
      D.native.subtype.baseChange T (collapse T (D.domainEquiv S e h) z) :=
  collapse_natural (D.domainEquiv S e h) e D.native.subtype (D.change S e).native.subtype
    (fun _ => rfl) z

/-- Once the first inclusion is retained, the second is retained exactly
when the composite retains the original inclusion. -/
theorem change_admits_iff (h : D.Admits S) :
    (D.change S e).Admits T ↔ D.Admits T := by
  let u := collapse T (D.domainEquiv S e h)
  constructor
  · intro a x y hxy
    obtain ⟨x, rfl⟩ := u.surjective x
    obtain ⟨y, rfl⟩ := u.surjective y
    exact congrArg u (a ((collapse T e).injective
      ((D.collapse_input e h x).trans (hxy.trans (D.collapse_input e h y).symm))))
  · intro a x y hxy
    apply u.injective
    exact a ((D.collapse_input e h x).symm.trans
      ((congrArg (collapse T e) hxy).trans (D.collapse_input e h y)))

/-- The unit acts on all local membership bits in the declared coordinates. -/
theorem unit_member {A : Type u} [AddCommGroup A] [Module R A]
    (a : R ⊗[R] M ≃ₗ[R] A) (x : A) :
    (D.change R a).member.value x ↔ D.member.value (unit a x) := by
  have v (z : R ⊗[R] D.native) : unit a (D.embed R a z) = (scalarUnit z : D.native).val :=
    (unit_apply a _).trans (DFunLike.congr_fun (scalarUnit_natural D.native.subtype) z)
  constructor
  · rintro ⟨z, rfl⟩
    rw [v]
    exact (scalarUnit z : D.native).property
  · intro hx
    let z : D.native := ⟨unit a x, hx⟩
    exact ⟨scalarUnit.symm z, (unit a).injective
      ((v _).trans (congrArg Subtype.val (scalarUnit.apply_symm_apply z)))⟩

/-- The tower square on input tensors in all three presentations. -/
theorem tower_embed (i : T ⊗[S] X ≃ₗ[T] U) (j : T ⊗[R] M ≃ₗ[T] V)
    (z : T ⊗[S] (D.change S e).native) :
    tower e i j ((D.change S e).embed T i z) =
      D.embed T j (collapse T (D.domainEquiv S e h) z) :=
  (tower_apply e i j _).trans (congrArg j (D.collapse_input e h z))

/-- All membership tests are preserved and reflected by the tower comparison. -/
theorem tower_member (h : D.Admits S) (i : T ⊗[S] X ≃ₗ[T] U) (j : T ⊗[R] M ≃ₗ[T] V) (x : U) :
    ((D.change S e).change T i).member.value x ↔
      (D.change T j).member.value (tower e i j x) := by
  rw [change_iff, change_iff]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (D.tower_embed e h i j z).symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (collapse T (D.domainEquiv S e h)).surjective z
    exact ⟨w, (tower e i j).injective ((D.tower_embed e h i j w).trans hz)⟩

end DomainTables

namespace PartialTables

open DomainTables

variable {N : Type u} [AddCommGroup N] [Module R N] (F : PartialTables R M N)

/-- Under the unit, the original partial graph is recovered, including the
tests outside the domain. -/
theorem unit_graph {A B : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (a : R ⊗[R] M ≃ₗ[R] A) (b : R ⊗[R] N ≃ₗ[R] B)
    (x : A) (y : B) :
    (F.change R a b F.domain.admits_unit).graph.value (x, y) ↔
      F.graph.value (unit a x, unit b y) := by
  have p (z : R ⊗[R] F.domain.native) :
      unit a (F.domain.embed R a z) = (scalarUnit z : F.domain.native).val :=
    (unit_apply a _).trans (DFunLike.congr_fun (scalarUnit_natural F.domain.native.subtype) z)
  have q (z : R ⊗[R] F.domain.native) :
      unit b (F.output R b z) = F.value (scalarUnit z) :=
    (unit_apply b _).trans (DFunLike.congr_fun (scalarUnit_natural F.value) z)
  rw [F.change_iff R a b F.domain.admits_unit]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    rw [p, q]
    exact F.graph_value _
  · intro h
    obtain ⟨t, ht⟩ := (F.graph_iff _ _).mp h
    let z : F.domain.native := ⟨unit a x, t⟩
    refine ⟨scalarUnit.symm z, (unit a).injective ?_, (unit b).injective ?_⟩
    · exact (p _).trans (congrArg Subtype.val (scalarUnit.apply_symm_apply z))
    · exact (q _).trans ((congrArg F.value (scalarUnit.apply_symm_apply z)).trans ht)

variable {X Y : Type u} [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
  {U V A B : Type u} [AddCommGroup U] [Module T U] [AddCommGroup V] [Module T V]
  [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
  (e : S ⊗[R] M ≃ₗ[S] X) (d : S ⊗[R] N ≃ₗ[S] Y) (h : F.domain.Admits S)
  (i : T ⊗[S] X ≃ₗ[T] U) (k : T ⊗[S] Y ≃ₗ[T] V)
  (j : T ⊗[R] M ≃ₗ[T] A) (l : T ⊗[R] N ≃ₗ[T] B)

/-- The value comparison uses the same domain comparison as the input. -/
theorem tower_output (z : T ⊗[S] (F.domain.change S e).native) :
    tower d k l ((F.change S e d h).output T k z) =
      F.output T l (collapse T (F.domain.domainEquiv S e h) z) :=
  (tower_apply d k l _).trans (congrArg l
    (collapse_natural (F.domain.domainEquiv S e h) d F.value (F.change S e d h).value
      (F.value_change S e d h) z))

/-- Both passes through a coefficient tower give exactly the same graph tests. -/
theorem tower_graph (a : F.domain.Admits T) (x : U) (y : V) :
    ((F.change S e d h).change T i k ((F.domain.change_admits_iff e h).mpr a)).graph.value (x, y) ↔
      (F.change T j l a).graph.value (tower e i j x, tower d k l y) := by
  rw [PartialTables.change_iff, PartialTables.change_iff]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨_, (F.domain.tower_embed e h i j z).symm, (F.tower_output e d h k l z).symm⟩
  · rintro ⟨z, hz, hy⟩
    obtain ⟨w, rfl⟩ := (collapse T (F.domain.domainEquiv S e h)).surjective z
    exact ⟨w, (tower e i j).injective ((F.domain.tower_embed e h i j w).trans hz),
      (tower d k l).injective ((F.tower_output e d h k l w).trans hy)⟩

end PartialTables

end

end SHIGURE.Reconstruction
