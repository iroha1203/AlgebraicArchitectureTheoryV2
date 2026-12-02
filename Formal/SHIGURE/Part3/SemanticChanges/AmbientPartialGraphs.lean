import Formal.SHIGURE.Part3.SemanticChanges.GenuineGuardedProgramTerms
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Displayed ambient partial arrows and their graphs

Construction 7.5 interprets a partial term on its displayed domain.
Its graph, tested on all generalized inputs, determines this presentation
up to a unique isomorphism over the input preserving its value.

## Implementation notes

A displayed mono retains the object on which the value arrow is defined.
Passing immediately to a subobject quotient would discard that particular
representative. Composition uses the pullback of the two participating legs.
-/

open CategoryTheory CategoryTheory.Limits

namespace SHIGURE.SemanticChanges.ProgramTerm

variable {D : Type*} [Category* D] {X Y V Z : D}

/-- A displayed domain and its value arrow for a partial term of Construction 7.5. -/
structure AmbientPartial (X Y : D) where
  /-- The mono presenting the domain inside the input. -/
  dom : MonoOver X
  /-- The term's value on its domain. -/
  val : (dom : D) ⟶ Y

namespace AmbientPartial

/-- The universal generalized input of a displayed partial arrow lies in its graph. -/
theorem stageGraph_self (p : AmbientPartial X Y) :
    StageGraph p.dom p.val p.dom.arrow p.val :=
  ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩

/-- Two outputs at the same generalized input agree because their domain lifts agree. -/
theorem stageGraph_functional (p : AmbientPartial X Y) {x : Z ⟶ X} {y y' : Z ⟶ Y}
    (hy : StageGraph p.dom p.val x y) (hy' : StageGraph p.dom p.val x y') : y = y' := by
  obtain ⟨i, hi, rfl⟩ := hy
  obtain ⟨j, hj, rfl⟩ := hy'
  have hij : i = j := (cancel_mono p.dom.arrow).mp (hi.trans hj.symm)
  rw [hij]

/-- Equality of graphs yields the domain comparison by lifting the universal inputs
in both directions. Cancellation against the two domain monos gives inverse laws. -/
noncomputable def graphExt (p q : AmbientPartial X Y)
    (h : ∀ (Z : D) (x : Z ⟶ X) (y : Z ⟶ Y),
      StageGraph p.dom p.val x y ↔ StageGraph q.dom q.val x y) :
    {e : (p.dom : D) ≅ (q.dom : D) //
      e.hom ≫ q.dom.arrow = p.dom.arrow ∧ e.hom ≫ q.val = p.val} := by
  apply Classical.choice
  obtain ⟨i, hi, hv⟩ := (h _ _ _).mp p.stageGraph_self
  obtain ⟨j, hj, _⟩ := (h _ _ _).mpr q.stageGraph_self
  have hij : i ≫ j = 𝟙 _ := (cancel_mono p.dom.arrow).mp (by
    rw [Category.assoc, hj, hi, Category.id_comp])
  have hji : j ≫ i = 𝟙 _ := (cancel_mono q.dom.arrow).mp (by
    rw [Category.assoc, hi, hj, Category.id_comp])
  exact ⟨⟨⟨i, j, hij, hji⟩, hi, hv⟩⟩

/-- A comparison over the input is unique since its target leg is monic. -/
theorem domainIso_unique (p q : AmbientPartial X Y) (e e' : (p.dom : D) ≅ (q.dom : D))
    (he : e.hom ≫ q.dom.arrow = p.dom.arrow) (he' : e'.hom ≫ q.dom.arrow = p.dom.arrow) :
    e = e' := by
  apply Iso.ext
  exact (cancel_mono q.dom.arrow).mp (he.trans he'.symm)

/-- Transport along an isomorphism respecting both legs preserves every generalized input and value. -/
theorem stageGraph_congr (p q : AmbientPartial X Y) (e : (p.dom : D) ≅ (q.dom : D))
    (hm : e.hom ≫ q.dom.arrow = p.dom.arrow) (hv : e.hom ≫ q.val = p.val)
    (x : Z ⟶ X) (y : Z ⟶ Y) :
    StageGraph p.dom p.val x y ↔ StageGraph q.dom q.val x y := by
  constructor
  · rintro ⟨i, hi, hy⟩
    exact ⟨i ≫ e.hom, by rw [Category.assoc, hm, hi], by rw [Category.assoc, hv, hy]⟩
  · rintro ⟨j, hj, hy⟩
    refine ⟨j ≫ e.inv, ?_, ?_⟩
    · rw [← hm, Category.assoc, e.inv_hom_id_assoc, hj]
    · rw [← hv, Category.assoc, e.inv_hom_id_assoc, hy]

/-- With a fixed displayed domain, the universal input determines the value arrow itself. -/
theorem val_eq_of_stageGraph_iff (m : MonoOver X) (v w : (m : D) ⟶ Y)
    (h : ∀ (Z : D) (x : Z ⟶ X) (y : Z ⟶ Y), StageGraph m v x y ↔ StageGraph m w x y) :
    v = w := by
  let p : AmbientPartial X Y := ⟨m, v⟩
  let q : AmbientPartial X Y := ⟨m, w⟩
  exact q.stageGraph_functional ((h _ _ _).mp p.stageGraph_self) q.stageGraph_self

/-- The graph is the graph of a given total arrow exactly when the displayed domain
covers the whole input and the total arrow restricts to the specified value. -/
theorem stageGraph_total_iff (p : AmbientPartial X Y) (f : X ⟶ Y) :
    (∀ (Z : D) (x : Z ⟶ X) (y : Z ⟶ Y), StageGraph p.dom p.val x y ↔ x ≫ f = y) ↔
      IsIso p.dom.arrow ∧ p.dom.arrow ≫ f = p.val := by
  constructor
  · intro h
    obtain ⟨j, hj, _⟩ := (h X (𝟙 X) f).mpr (Category.id_comp f)
    have hinv : p.dom.arrow ≫ j = 𝟙 _ := (cancel_mono p.dom.arrow).mp (by
      rw [Category.assoc, hj, Category.comp_id, Category.id_comp])
    exact ⟨⟨⟨j, hinv, hj⟩⟩, (h _ _ _).mp p.stageGraph_self⟩
  · rintro ⟨hi, hv⟩ Z x y
    letI : IsIso p.dom.arrow := hi
    constructor
    · rintro ⟨k, rfl, rfl⟩
      rw [Category.assoc, hv]
    · rintro rfl
      refine ⟨x ≫ inv p.dom.arrow, ?_, ?_⟩
      · simp
      · rw [← hv, Category.assoc, IsIso.inv_hom_id_assoc]

/-- Compose the displayed partial arrows of Construction 7.5 on the pullback
of the first value and the second domain. -/
noncomputable def comp (p : AmbientPartial X Y) (q : AmbientPartial Y V)
    [HasPullback p.val q.dom.arrow] : AmbientPartial X V where
  dom := MonoOver.mk (pullback.fst p.val q.dom.arrow ≫ p.dom.arrow)
  val := pullback.snd p.val q.dom.arrow ≫ q.val

/-- At every stage the pullback composite has exactly the relational composite graph. -/
theorem stageGraph_comp_iff (p : AmbientPartial X Y) (q : AmbientPartial Y V)
    [HasPullback p.val q.dom.arrow] (x : Z ⟶ X) (z : Z ⟶ V) :
    StageGraph (p.comp q).dom (p.comp q).val x z ↔
      ∃ y : Z ⟶ Y, StageGraph p.dom p.val x y ∧ StageGraph q.dom q.val y z := by
  apply (stageGraph_bind_iff p.dom p.val q.dom q.val (p.comp q).dom
    (pullback.fst _ _) (pullback.snd _ _) rfl (IsPullback.of_hasPullback _ _) x z).trans
  constructor
  · rintro ⟨k, hk, hy⟩
    exact ⟨k ≫ p.val, ⟨k, hk, rfl⟩, hy⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, hy⟩
    exact ⟨k, hk, hy⟩

end AmbientPartial

end SHIGURE.SemanticChanges.ProgramTerm
