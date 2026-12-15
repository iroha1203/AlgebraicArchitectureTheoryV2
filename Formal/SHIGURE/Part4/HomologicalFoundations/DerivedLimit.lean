import Formal.SHIGURE.Part4.HomologicalFoundations.TowerUniversal

/-!
# The universal cohomological δ-functor of countable towers (Appendix C.4)

Implementation notes. We use the defining universal property of the right
derived functors. This tests extensions against every sequence of target
functors with natural connecting maps and zero consecutive composites. No
choice of injective resolutions or of target comparison is part of the data.
The two terms of the shift complex contribute their kernel and cokernel.
-/

noncomputable section
namespace SHIGURE.CountableTower.Tower

open CategoryTheory
universe u v
variable {R : Type u} [CommRing R] {A B C : Tower.{u,v} R}

/-- C.4, cohomology of the two-term shift model in every degree. -/
def derivedLimit (R : Type u) [CommRing R] : ℕ → (Tower.{u,v} R ⥤ ModuleCat.{v} R)
  | 0 => limFunctor
  | 1 => limOneFunctor
  | _ + 2 => (Functor.const _).obj (ModuleCat.of R PUnit)

/-- The zeroth derived limit is the kernel functor. -/
theorem derivedLimit_zero : derivedLimit.{u,v} R 0 = limFunctor := rfl

/-- The first derived limit is the cokernel functor. -/
theorem derivedLimit_one : derivedLimit.{u,v} R 1 = limOneFunctor := rfl

/-- Higher terms of the universal sequence vanish at every tower. -/
theorem derivedLimit_higher (n : ℕ) (X : Tower.{u,v} R) :
    Limits.IsZero ((derivedLimit R (n+2)).obj X) :=
  ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit)

/-- The only nonzero connecting operation is the snake map in degree zero. -/
def derivedConnecting (R : Type u) [CommRing R] (n : ℕ) :
    Connecting (derivedLimit.{u,v} R n) (derivedLimit R (n+1)) :=
  match n with
  | 0 => shiftConnecting R
  | _ + 1 => {
    δ := fun _ => 0
    zero := fun _ _ => rfl
    natural := fun _ _ _ _ _ _ _ _ => map_zero _ }

/-- C.4, exactness at each middle object in the long sequence. -/
theorem derivedLimit_exact (s : SES A B C) (n : ℕ) :
    Function.Exact ((derivedLimit R n).map s.i).hom ((derivedLimit R n).map s.p).hom := by
  match n with
  | 0 => exact exact_mapL _ _ s.mono s.exact
  | 1 => exact exact_mapL1 _ _ s.epi s.exact
  | n+2 =>
    intro x
    exact ⟨fun _ => ⟨0, (ModuleCat.subsingleton_of_isZero (derivedLimit_higher n B)).elim _ _⟩,
      fun _ => (ModuleCat.subsingleton_of_isZero (derivedLimit_higher n C)).elim _ _⟩

/-- C.4, exactness immediately before each connecting map. -/
theorem derivedLimit_exact_before (s : SES A B C) (n : ℕ) :
    Function.Exact ((derivedLimit R n).map s.p).hom ((derivedConnecting R n).δ s) := by
  match n with
  | 0 => exact exact_mapL_connecting _ _ s.mono s.epi s.exact
  | 1 => exact fun x => ⟨fun _ => mapL1_surjective s.epi x, fun _ => rfl⟩
  | n+2 => exact fun _ => ⟨fun _ => ⟨0, (ModuleCat.subsingleton_of_isZero (derivedLimit_higher n C)).elim _ _⟩, fun _ => rfl⟩

/-- C.4, exactness immediately after each connecting map. -/
theorem derivedLimit_exact_after (s : SES A B C) (n : ℕ) :
    Function.Exact ((derivedConnecting R n).δ s) ((derivedLimit R (n+1)).map s.i).hom := by
  match n with
  | 0 => exact exact_connecting_mapL1 _ _ s.mono s.epi s.exact
  | n+1 =>
    intro x
    exact ⟨fun _ => ⟨0, (ModuleCat.subsingleton_of_isZero (derivedLimit_higher n A)).elim _ _⟩,
      fun _ => (ModuleCat.subsingleton_of_isZero (derivedLimit_higher n B)).elim _ _⟩

variable (F : ℕ → Tower.{u,v} R ⥤ ModuleCat.{v} R)
  (d : ∀ n, Connecting (F n) (F (n+1))) (α : limFunctor ⟶ F 0)

/-- Extend a transformation out of the limit to all degrees of the shift model. -/
def derivedComparison : ∀ n, derivedLimit R n ⟶ F n
  | 0 => α
  | 1 => (d 0).extend α
  | _+2 => 0

/-- At degree one, the target connecting map kills every comparison value
because the preceding map on source cokernels is surjective. -/
theorem derivedComparison_one (s : SES A B C) (x : C.L1) :
    (d 1).δ s (((d 0).extend α).app C x) = 0 := by
  obtain ⟨y, rfl⟩ := mapL1_surjective s.epi x
  have h := DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (((d 0).extend α).naturality s.p)) y
  exact (congrArg ((d 1).δ s) h).trans ((d 1).zero s _)

/-- The comparison respects every connecting map of every short exact sequence. -/
theorem derivedComparison_connects (s : SES A B C) (n : ℕ)
    (x : (derivedLimit R n).obj C) :
    (derivedComparison F d α (n+1)).app A ((derivedConnecting R n).δ s x) =
      (d n).δ s ((derivedComparison F d α n).app C x) := by
  match n with
  | 0 => exact (d 0).extend_delta α s x
  | 1 => exact (derivedComparison_one F d α s x).symm
  | n+2 => exact (map_zero ((d (n+2)).δ s)).symm

/-- Appendix C.4, the universal property identifying the right derived functors
of the countable inverse limit, with no assumptions on the input tower. -/
theorem derivedLimit_universal :
    ∃! β : ∀ n, derivedLimit R n ⟶ F n,
      β 0 = α ∧ ∀ n {X Y Z : Tower.{u,v} R} (s : SES X Y Z) (x : (derivedLimit R n).obj Z),
        (β (n+1)).app X ((derivedConnecting R n).δ s x) = (d n).δ s ((β n).app Z x) := by
  refine ⟨derivedComparison F d α, ⟨rfl, fun n _ _ _ s x =>
    derivedComparison_connects F d α s n x⟩, ?_⟩
  rintro β ⟨h0, h⟩
  funext n
  match n with
  | 0 => exact h0
  | 1 =>
    apply ((d 0).existsUnique_extension α).unique
    · intro X Y Z s x
      have e := h 0 s x
      rw [h0] at e
      exact e
    · exact fun s x => (d 0).extend_delta α s x
  | n+2 =>
    apply NatTrans.ext
    funext X
    exact (derivedLimit_higher n X).eq_of_src _ _

end SHIGURE.CountableTower.Tower
