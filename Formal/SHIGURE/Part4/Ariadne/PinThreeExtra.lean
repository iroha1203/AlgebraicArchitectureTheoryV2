import Formal.SHIGURE.Part4.Ariadne.PinThreeValues

/-! # A free internal variable in Proposition 11.10

## Implementation notes

Every edge is a loop at the fixed vertex, so an equivalence induces a
bijection on objects even when isolated vertices carry automorphisms.
Counting via the finite image of z lets us rule out any equivalence,
including one with no compatibility requirement on z.
-/

noncomputable section
namespace SHIGURE.Ariadne.Pin.Three
open CategoryTheory
variable (E I : Type) (b allow : Bool)

/-- In the loop presentations of Proposition 11.10 a reidentification
fixes both ends of every edge, hence preserves all actual operations. -/
theorem eq_of_hom {p q : Obj E I b allow} (f : p ⟶ q) : p = q := by
  apply Repair.ext
  funext e
  have h := f.square e
  rw [f.fixed e.2.1 e.2.2.property.2, f.fixed e.1 e.2.2.property.1] at h
  change p.op e ≫ 𝟙 _ = 𝟙 _ ≫ q.op e at h
  rwa [Category.comp_id, Category.id_comp] at h

/-- For the two original words of Proposition 11.10, recovering y from
z determines the repair as long as there are no extra loops. -/
theorem shared_injective :
    Function.Injective (fun p : Obj Empty I b allow =>
      read Empty I b allow p (loop Empty I .z)) := by
  intro p q hz
  obtain ⟨hp, _⟩ := (mem_read Empty I b allow _).mp ⟨p, rfl⟩
  obtain ⟨hq, _⟩ := (mem_read Empty I b allow _).mp ⟨q, rfl⟩
  have hy := congrArg (mul b) (hp.symm.trans (hz.trans hq))
  rw [involution, involution] at hy
  apply value_injective (layout Empty I b) (unit Empty I) (unit Empty I)
    (fun _ => 0) (align Empty I b) (S := scope Empty I b allow)
  funext e
  rw [← loop_name Empty I e]
  cases name Empty I e with
  | z => exact hz
  | y => exact hy
  | extra i => exact i.elim

/-- Proposition 11.10. Every permitted z has exactly one lift to an
object in each of the original regions. -/
theorem unique_shared_iff (a : F) :
    (∃! p : Obj Empty I b allow, read Empty I b allow p (loop Empty I .z) = a) ↔
      (allow = false → a = 0) := by
  refine ⟨fun h => (shared_iff Empty I b allow a).mp h.exists, fun h => ?_⟩
  obtain ⟨p, hp⟩ := (shared_iff Empty I b allow a).mpr h
  exact ⟨p, hp, fun _ hq => shared_injective I b allow (hq.trans hp.symm)⟩

/-- Proposition 11.10. Assigning zero and one to the extra loop gives
two nonisomorphic repairs above zero for either permission on y. -/
theorem extra_not_iso :
    ∃ p q : Obj Unit I b allow,
      read Unit I b allow p (loop Unit I .z) = 0 ∧
      read Unit I b allow q (loop Unit I .z) = 0 ∧ ¬ Nonempty (p ≅ q) := by
  obtain ⟨p, hp⟩ := (realizes Unit I b allow 0 (fun _ => 0)).mpr (fun _ => rfl)
  obtain ⟨q, hq⟩ := (realizes Unit I b allow 0 (fun _ => 1)).mpr (fun _ => rfl)
  have h0 : mul b 0 = 0 := by
    cases b
    · rfl
    · exact add_zero _
  refine ⟨p, q, (congrFun hp _).trans h0, (congrFun hq _).trans h0, ?_⟩
  rintro ⟨i⟩
  have he := congrArg (read Unit I b allow) (eq_of_hom Unit I b allow i.hom)
  exact zero_ne_one (α := F)
    (congrFun (hp.symm.trans (he.trans hq)) (loop Unit I (.extra ())))

/-- Counting lemma for Proposition 11.10. An injective reading of a
finite image forces any equinumerous reading onto it to be injective. -/
private theorem injective_of_same_range {X Y : Type*} (f : X → F) (g : Y → F)
    (e : X ≃ Y) (hf : Function.Injective f) (h : Set.range f = Set.range g) :
    Function.Injective g := by
  let d := e.symm.trans ((Equiv.ofInjective f hf).trans (Equiv.setCongr h))
  letI : Finite Y := Finite.of_injective (f ∘ e.symm) (hf.comp e.symm.injective)
  have hg : Function.Injective (Set.rangeFactorization g) :=
    (Finite.injective_iff_surjective_of_equiv d).mpr Set.rangeFactorization_surjective
  exact Set.rangeFactorization_injective.mp hg

/-- Proposition 11.10. Adding a free internal loop changes the repair
groupoid for both permissions, even across different choices of word
and arbitrary families of isolated vertices. -/
theorem no_equivalence_extra (I J : Type) (b b' allow : Bool) :
    ¬ Nonempty (Obj Empty I b allow ≌ Obj Unit J b' allow) := by
  rintro ⟨e⟩
  let d : Obj Empty I b allow ≃ Obj Unit J b' allow := {
    toFun := e.functor.obj
    invFun := e.inverse.obj
    left_inv p := eq_of_hom Empty I b allow (e.unitIso.app p).inv
    right_inv q := eq_of_hom Unit J b' allow (e.counitIso.app q).hom
  }
  have hinj := injective_of_same_range
    (fun p => read Empty I b allow p (loop Empty I .z))
    (fun q => read Unit J b' allow q (loop Unit J .z))
    d (shared_injective I b allow) (Set.ext fun a =>
      (shared_iff Empty I b allow a).trans (shared_iff Unit J b' allow a).symm)
  obtain ⟨p, q, hp, hq, h⟩ := extra_not_iso J b' allow
  exact h ⟨eqToIso (hinj (hp.trans hq.symm))⟩

end SHIGURE.Ariadne.Pin.Three
