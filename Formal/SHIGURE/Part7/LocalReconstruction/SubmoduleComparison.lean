import Formal.SHIGURE.Part7.LocalReconstruction.PartialTables

/-! # All comparisons preserving a domain and its partial operation

## Implementation notes

Membership and graph tests are positive preservation conditions.
In particular the input map may send an undefined tensor to a defined
one, and need not have a linear inverse. Both the membership and value
comparisons use the entire domain submodule.
-/

universe u

namespace SHIGURE.Reconstruction

noncomputable section

variable {R M N X Y : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

namespace DomainTables

/-- A comparison must carry every admitted input to an admitted input. -/
def Sends (D : DomainTables R M) (E : DomainTables R X) (f : M →ₗ[R] X) : Prop :=
  ∀ x, D.member.value x → E.member.value (f x)

/-- Its actual factorization through the target submodule. -/
def Sends.factor {D : DomainTables R M} {E : DomainTables R X} {f : M →ₗ[R] X}
    (h : D.Sends E f) : D.native →ₗ[R] E.native :=
  (f.comp D.native.subtype).codRestrict E.native fun x => h x.val x.property

/-- A table admitting the whole scalar line, including its nonzero elements. -/
def allScalars (R : Type u) [CommRing R] : DomainTables R R where
  member := Tables.read fun _ => True
  inclusion := Tables.read fun p => p.1 = p.2
  agrees _ _ := ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  zero := trivial
  add _ _ _ _ := trivial
  smul _ _ _ := trivial

/-- The zero linear comparison collapses the whole scalar line into
the zero submodule, whereas the identity misses that submodule at one. -/
theorem sends_tests (R : Type u) [CommRing R] [Nontrivial R] :
    let D := allScalars R
    D.Sends (zeroTable R) 0 ∧ ¬ D.Sends (zeroTable R) LinearMap.id := by
  intro D
  refine ⟨fun _ _ => rfl, fun h => ?_⟩
  exact (zero_tests R).2.1 (h 1 trivial)

/-- The graph of the inclusion imposes precisely the forward condition. -/
theorem sends_iff_inclusion (D : DomainTables R M) (E : DomainTables R X)
    (f : M →ₗ[R] X) :
    D.Sends E f ↔ ∀ x y, D.inclusion.value (x, y) → E.inclusion.value (f x, f y) := by
  constructor
  · intro h x y t
    obtain ⟨hx, rfl⟩ := (D.agrees _ _).mp t
    exact (E.agrees _ _).mpr ⟨h x hx, rfl⟩
  · intro h x hx
    exact ((E.agrees _ _).mp (h x x ((D.agrees _ _).mpr ⟨hx, rfl⟩))).1

/-- Membership transport is precisely the original factorization square.
Injectivity of the target inclusion makes the factor unique. -/
theorem sends_iff (D : DomainTables R M) (E : DomainTables R X) (f : M →ₗ[R] X) :
    D.Sends E f ↔ ∃! u : D.native →ₗ[R] E.native,
      E.native.subtype.comp u = f.comp D.native.subtype := by
  constructor
  · intro h
    exact ⟨h.factor, rfl, fun u hu =>
      LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun hu x)⟩
  · rintro ⟨u, hu, _⟩ x hx
    have h := DFunLike.congr_fun hu (⟨x, hx⟩ : D.native)
    change (u ⟨x, hx⟩).val = f x at h
    rw [← h]
    exact (u ⟨x, hx⟩).property

/-- Identities preserve all tests. -/
theorem sends_id (D : DomainTables R M) : D.Sends D LinearMap.id := fun _ hx => hx

/-- Membership transport is closed under arbitrary compositions. -/
theorem Sends.comp {A : Type u} [AddCommGroup A] [Module R A]
    {D : DomainTables R M} {E : DomainTables R X} {H : DomainTables R A}
    {f : M →ₗ[R] X} {g : X →ₗ[R] A} (h : D.Sends E f) (k : E.Sends H g) :
    D.Sends H (g.comp f) := fun x hx => k (f x) (h x hx)

end DomainTables

namespace PartialTables

/-- The primitive comparison equation on defined input and output pairs. -/
def Preserves (F : PartialTables R M N) (G : PartialTables R X Y)
    (f : M →ₗ[R] X) (g : N →ₗ[R] Y) : Prop :=
  ∀ x y, F.graph.value (x, y) → G.graph.value (f x, g y)

/-- On the unrestricted identity operation a pair of zero maps preserves
all defined outputs. Keeping the input fixed and erasing the output fails. -/
theorem preservation_tests (R : Type u) [CommRing R] [Nontrivial R] :
    let P := (DomainTables.allScalars R).native
    let F := read P P.subtype
    F.Preserves F 0 0 ∧ ¬ F.Preserves F LinearMap.id 0 := by
  intro P F
  have h : F.graph.value (1, 1) := ⟨trivial, rfl⟩
  refine ⟨fun _ _ _ => ⟨P.zero_mem, rfl⟩, fun e => ?_⟩
  exact one_ne_zero (F.unique h (e 1 1 h))

variable {F : PartialTables R M N} {G : PartialTables R X Y} {f : M →ₗ[R] X} {g : N →ₗ[R] Y}

/-- Graph transport preserves every admitted input. -/
theorem Preserves.sends (h : F.Preserves G f g) : F.domain.Sends G.domain f :=
  fun x hx => (G.defined _).mpr ⟨g (F.value ⟨x, hx⟩), h _ _ (F.graph_value ⟨x, hx⟩)⟩

/-- The output equation holds throughout the submodule. -/
theorem Preserves.value (h : F.Preserves G f g) (x : F.domain.native) :
    g (F.value x) = G.value (h.sends.factor x) :=
  G.unique (h _ _ (F.graph_value x)) (G.graph_value (h.sends.factor x))

/-- Simultaneous recovery of the two native squares. -/
theorem preserves_iff :
    F.Preserves G f g ↔ ∃! u : F.domain.native →ₗ[R] G.domain.native,
      G.domain.native.subtype.comp u = f.comp F.domain.native.subtype ∧
      G.value.comp u = g.comp F.value := by
  constructor
  · intro h
    exact ⟨h.sends.factor, ⟨rfl, LinearMap.ext fun x => (h.value x).symm⟩,
      fun u hu => LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun hu.1 x)⟩
  · rintro ⟨u, ⟨hi, hv⟩, _⟩ x y h
    obtain ⟨hx, rfl⟩ := (F.graph_iff _ _).mp h
    have i := DFunLike.congr_fun hi (⟨x, hx⟩ : F.domain.native)
    have v := DFunLike.congr_fun hv (⟨x, hx⟩ : F.domain.native)
    change (u ⟨x, hx⟩).val = f x at i
    change G.value (u ⟨x, hx⟩) = g (F.value ⟨x, hx⟩) at v
    rw [← i, ← v]
    exact G.graph_value _

/-- Identities preserve all partial values. -/
theorem preserves_id (F : PartialTables R M N) : F.Preserves F LinearMap.id LinearMap.id :=
  fun _ _ h => h

/-- Closure of the comparison equations under composition. -/
theorem Preserves.comp {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {H : PartialTables R A B} {i : X →ₗ[R] A} {j : Y →ₗ[R] B}
    (h : F.Preserves G f g) (k : G.Preserves H i j) :
    F.Preserves H (i.comp f) (j.comp g) := fun x y t => k _ _ (h x y t)

end PartialTables

end

end SHIGURE.Reconstruction
