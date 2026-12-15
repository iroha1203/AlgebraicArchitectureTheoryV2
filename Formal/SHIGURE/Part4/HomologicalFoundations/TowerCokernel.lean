import Formal.SHIGURE.Part4.HomologicalFoundations.TowerSequence

/-!
# Quotients of towers in the comparison of connecting maps (Appendix C.4)

Implementation notes. Stagewise quotients allow arbitrary short exact
sequences to be compared with the auxiliary-product sequence. Working with
linear maps on representatives also gives the factorization used below in
the universal property for all target connecting maps.
-/

noncomputable section
namespace SHIGURE.CountableTower.Tower

open CategoryTheory
universe u v w
variable {R : Type u} [CommRing R] {A B C : Tower.{u,v} R}

section Linear
variable {X Y Z : Type v} {P : Type w}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup P]
  [Module R X] [Module R Y] [Module R Z] [Module R P]
  {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z}

/-- Factor through a surjective second map of an exact pair in C.4. -/
def descend (h : Function.Exact f g) (hg : Function.Surjective g)
    (k : Y →ₗ[R] P) (hk : ∀ x, k (f x) = 0) : Z →ₗ[R] P :=
  ((LinearMap.range f).liftQ k (by rintro _ ⟨x, rfl⟩; exact hk x)).comp
    (h.linearEquivOfSurjective hg).symm.toLinearMap

/-- C.4, the factorization recovers the original map before passing to the quotient. -/
theorem descend_apply (h : Function.Exact f g) (hg : Function.Surjective g)
    (k : Y →ₗ[R] P) (hk : ∀ x, k (f x) = 0) (y : Y) :
    descend h hg k hk (g y) = k y := by
  let e := h.linearEquivOfSurjective hg
  unfold descend
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have he : (h.linearEquivOfSurjective hg).symm (g y) = Submodule.Quotient.mk y :=
    e.symm_apply_apply (Submodule.Quotient.mk y)
  rw [he]
  rfl

end Linear

/-- C.4, the tower of stagewise cokernels. -/
def quotient (f : A ⟶ B) : Tower.{u,v} R where
  obj n := ModuleCat.of R (B.obj n ⧸ LinearMap.range (f.app n))
  step n := Submodule.mapQ _ _ (B.step n) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨A.step n x, f.comm n x⟩)

/-- The componentwise quotient maps form a map of towers. -/
def project (f : A ⟶ B) : B ⟶ quotient f where
  app n := (LinearMap.range (f.app n)).mkQ
  comm _ _ := rfl

/-- The quotient gives a short exact sequence for every stagewise injection. -/
def quotientSES (f : A ⟶ B) (hf : ∀ n, Function.Injective (f.app n)) :
    SES A B (quotient f) where
  i := f
  p := project f
  mono := hf
  epi n := (LinearMap.range (f.app n)).mkQ_surjective
  exact n := LinearMap.exact_map_mkQ_range (f.app n)

/-- C.4, extend a left square to a morphism of short exact sequences. -/
theorem SES.extend {A' B' C' : Tower.{u,v} R} (s : SES A B C) (t : SES A' B' C')
    (a : A ⟶ A') (b : B ⟶ B') (hi : s.i ≫ b = a ≫ t.i) :
    ∃ c : C ⟶ C', s.p ≫ c = b ≫ t.p := by
  have hz (n : ℕ) (x : A.obj n) :
      (t.p.app n).comp (b.app n) (s.i.app n x) = 0 := by
    change t.p.app n ((s.i ≫ b).app n x) = 0
    rw [hi]
    exact (t.exact n _).mpr ⟨a.app n x, rfl⟩
  let c (n : ℕ) := descend (s.exact n) (s.epi n) _ (hz n)
  have hc (n : ℕ) (x : B.obj n) : c n (s.p.app n x) = t.p.app n (b.app n x) :=
    descend_apply _ _ _ (hz n) _
  have hcomm (n : ℕ) (x : C.obj (n+1)) :
      c n (C.step n x) = C'.step n (c (n+1) x) := by
    obtain ⟨y, rfl⟩ := s.epi _ x
    rw [← s.p.comm, hc, hc, b.comm, t.p.comm]
  exact ⟨⟨c, hcomm⟩, Hom.ext (funext fun n => LinearMap.ext (hc n))⟩

end SHIGURE.CountableTower.Tower
