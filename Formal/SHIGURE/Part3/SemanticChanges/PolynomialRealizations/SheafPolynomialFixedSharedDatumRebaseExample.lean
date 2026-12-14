import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedDatumRebase
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedObservation

/-! # Refix the original positive and negative observation maps -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared.ObservationExample

open CategoryTheory SemanticChanges NativeFixedReduct
open NativeCopyingTotalConsumers.ObservationFixture (chosen)
open SheafPolynomialBasicExamples (base)

/-- Conjugating a candidate by a native datum lift can only yield a fixed map
if the original candidate fixed its datum. -/
private theorem conjugation_reflects_fixed {C E : Type*} [Category* C] [Category* E]
    (p : C ⥤ E) {d d' : E} {A : p.Fiber d} {B : p.Fiber d'}
    (e : d ≅ d') (u : A.val ≅ B.val)
    (square : p.map u.hom ≫ eqToHom B.property = eqToHom A.property ≫ e.hom)
    (H : A.val ⟶ A.val)
    (fixed : Fixes p B B (u.inv ≫ H ≫ u.hom)) : Fixes p A A H := by
  let reduced := p.mapIso u
  have lifted : reduced.hom ≫ eqToHom B.property = eqToHom A.property ≫ e.hom := square
  change p.map H ≫ eqToHom A.property = eqToHom A.property
  apply (cancel_mono e.hom).1
  rw [Category.assoc, ← lifted]
  apply (cancel_epi reduced.inv).1
  rw [Iso.inv_hom_id_assoc]
  simpa only [Fixes, CategoryTheory.Functor.map_comp, Category.assoc] using fixed

/-- Rejection of a conjugated candidate in the actual strict target fiber. -/
private def rejectsConjugated {C E : Type*} [Category* C] [Category* E]
    (p : C ⥤ E) {d d' : E} {A : p.Fiber d} {B : p.Fiber d'}
    (u : A.val ≅ B.val) (H : A.val ⟶ A.val) : Prop :=
  ¬ ∃ h : B ⟶ B, h.val = u.inv ≫ H ≫ u.hom

/-- Prove strict rejection before substituting the concrete polynomial total category. -/
private theorem rejectsConjugated_of_rejects {C E : Type*} [Category* C] [Category* E]
    (p : C ⥤ E) {d d' : E} {A : p.Fiber d} {B : p.Fiber d'}
    (e : d ≅ d') (u : A.val ≅ B.val)
    (square : p.map u.hom ≫ eqToHom B.property = eqToHom A.property ≫ e.hom)
    (H : A.val ⟶ A.val) (rejects : ¬ ∃ h : A ⟶ A, h.val = H) :
    rejectsConjugated p (A := A) (B := B) u H := by
  rintro ⟨h, equal⟩
  have fixed := (fixes_iff p B B h.val).2 h.property
  rw [equal] at fixed
  exact rejects ⟨⟨H, (fixes_iff p A A H).1
    (conjugation_reflects_fixed p (A := A) (B := B) e u square H fixed)⟩, rfl⟩

/-- Use the independently prescribed sheaf pullback along the identity and
the genuine inverse of its module comparison to rebase the integral datum. -/
private def datumIso : data ≅ (SharedModels.pullback (𝟙 base)).obj data :=
  ((SharedModels.pullbackId base).app data).symm

/-- The original state collapse still belongs to the strict fiber after refixing the actual data. -/
def rebasedCollapse :=
  (rebaseTotal chosen larger datumIso).map accepted

/-- The ambient collapse that changes the fixed value is still rejected after
conjugation by the actual data-changing native comparison. -/
theorem rejectsRebasedValueCollapse :
    rejectsConjugated (totalReduct chosen larger base) (A := object)
      (B := (rebaseTotalPoint chosen larger datumIso object).1)
      (rebaseTotalPoint chosen larger datumIso object).2.val (ambientChange false) := by
  let p := totalReduct chosen larger base
  let point := rebaseTotalPoint chosen larger datumIso object
  exact rejectsConjugated_of_rejects p (A := object) (B := point.1) datumIso point.2.val point.2.property
    (ambientChange false) rejectsChangedValue

/-- Conjugation carries any existing fiber arrow to the strict target.
Prove the equation before specializing the functor to the polynomial reduct. -/
private theorem conjugation_accepts {C E : Type*} [Category* C] [Category* E]
    (p : C ⥤ E) {d d' : E} (e : d ≅ d')
    (lift : ∀ A : p.Fiber d, Σ B : p.Fiber d', {u : A.val ≅ B.val //
      p.map u.hom ≫ eqToHom B.property = eqToHom A.property ≫ e.hom})
    (A : p.Fiber d) (a : A ⟶ A) :
    ¬ rejectsConjugated p (A := A) (B := (lift A).1) (lift A).2.val a.val :=
  fun h => h ⟨(conjugateFiberMaps p e lift).map a, rfl⟩

/-- In Setting 7.1 the collapse fixing the designated value still gives a
strict arrow after rebasing, so the same rejection test fails on it. -/
theorem not_rejects_rebased_state_collapse :
    ¬ rejectsConjugated (totalReduct chosen larger base) (A := object)
      (B := (rebaseTotalPoint chosen larger datumIso object).1)
      (rebaseTotalPoint chosen larger datumIso object).2.val (ambientChange true) :=
  conjugation_accepts (totalReduct chosen larger base) datumIso
    (rebaseTotalPoint chosen larger datumIso) object accepted

end SHIGURE.PolynomialRealizations.FixedShared.ObservationExample
