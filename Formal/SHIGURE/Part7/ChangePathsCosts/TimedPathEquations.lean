import Formal.SHIGURE.Part7.ChangePathsCosts.AdmissiblePathsCosts
import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathComparisons

/-! # Endpoint and connecting equations at zero and positive lengths (Theorem E.6)

## Implementation notes

The adjacent connection is the composite through the recorded intermediate model.
We keep that model and its two incidences for exact object readback. On comparisons
the two incidences determine the intervening vertex component uniquely. This permits
checking just the step components and the displayed equations of Theorem E.6 on
paths with two fixed endpoints. Additional fixed conditions use the full equations
of `Compatible`.
-/

namespace SHIGURE.TimedPaths

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges
  SHIGURE.AdmissiblePathsCosts

universe c ch e eh

variable {C : Type c} [Category.{ch} C] {E : Type e} [Groupoid.{eh} E]
    {F : E ⥤ ChangeGroupoid C} {a b : C}

section Zero

/-- At zero steps, exactly one model and two independently chosen endpoint isomorphisms remain. -/
abbrev StationaryRows (a b : C) := Σ v : C, (v ≅ a) × (v ≅ b)

/-- Eliminate the empty step and incidence products without identifying the two endpoints. -/
def stationaryRowsEquiv (F : E ⥤ ChangeGroupoid C) (a b : C) :
    Rows F 0 (position 0) (fixed a b) ≃ StationaryRows a b where
  toFun x := ⟨x.1 0, x.2.2.2.2 false, x.2.2.2.2 true⟩
  invFun x := ⟨fun _ => x.1, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by
    intro k
    cases k with
    | false => exact x.2.1
    | true => exact x.2.2⟩
  left_inv := by
    rintro ⟨v, r, s, t, h⟩
    obtain ⟨w, rfl⟩ : ∃ w, v = fun _ => w :=
      ⟨v 0, funext fun i => congrArg v (@Subsingleton.elim (Fin 1) _ i 0)⟩
    have hr : r = Fin.elim0 := funext fun i => i.elim0
    subst r
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Prod.ext
    · exact funext fun i => i.elim0
    · apply Prod.ext
      · exact funext fun i => i.elim0
      · funext k
        cases k <;> rfl
  right_inv _ := rfl

/-- Theorem E.6. Exact object reconstruction at length zero. -/
def stationaryEquiv (F : E ⥤ ChangeGroupoid C) (a b : C) :
    Between F a b 0 ≃ StationaryRows a b :=
  (rowsEquiv F 0 (position 0) (fixed a b)).symm.trans (stationaryRowsEquiv F a b)

/-- Theorem E.6. A zero-step comparison exists exactly when one vertex isomorphism
satisfies both endpoint equations. -/
theorem stationary_hom_iff (x y : Between F a b 0) :
    Nonempty (x ⟶ y) ↔ ∃ u : (x.fst.vertex 0).of ≅ (y.fst.vertex 0).of,
      u.hom ≫ (generalFixedIdentification y false).hom = (generalFixedIdentification x false).hom ∧
      u.hom ≫ (generalFixedIdentification y true).hom = (generalFixedIdentification x true).hom := by
  constructor
  · rintro ⟨f⟩
    exact ⟨(f.fst.vertex 0).iso, generalFixedPath_comparison f false,
      generalFixedPath_comparison f true⟩
  · rintro ⟨u, hl, hr⟩
    let v (i : Fin 1) : x.fst.vertex i ⟶ y.fst.vertex i :=
      cast (congrArg (fun k => x.fst.vertex k ⟶ y.fst.vertex k) (Subsingleton.elim 0 i))
        (show x.fst.vertex 0 ⟶ y.fst.vertex 0 from ⟨u⟩)
    refine ⟨assembleHom (x := x) (y := y) (v, fun i => i.elim0)
      ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩⟩
    intro k
    cases k with
    | false => exact hl
    | true => exact hr

end Zero

section Positive

variable {n : ℕ} {x y : Between F a b (n + 1)}

/-- The specified connection from the end of one rule to the start of the next rule. -/
def connection (x : Between F a b (n + 1)) (i : Fin n) :
    (F.obj (x.fst.edge i.castSucc)).of.right ≅ (F.obj (x.fst.edge i.succ)).of.left :=
  x.fst.targetIso i.castSucc ≪≫ x.fst.sourceIso i.succ

/-- External source identification read from the first incidence and the initial pin. -/
def initialIso (x : Between F a b (n + 1)) : (F.obj (x.fst.edge 0)).of.left ≅ a :=
  (x.fst.sourceIso 0).symm ≪≫ generalFixedIdentification x false

/-- External target identification read from the last incidence and the final pin. -/
def finalIso (x : Between F a b (n + 1)) :
    (F.obj (x.fst.edge (Fin.last n))).of.right ≅ b :=
  x.fst.targetIso (Fin.last n) ≪≫ generalFixedIdentification x true

/-- The two incidence squares imply the connection equation in Theorem E.6. -/
theorem connection_comm (f : x ⟶ y) (i : Fin n) :
    (F.map (f.fst.edge i.castSucc)).iso.hom.right ≫ (connection y i).hom =
      (connection x i).hom ≫ (F.map (f.fst.edge i.succ)).iso.hom.left := by
  simp only [connection, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, f.fst.target_comm, Category.assoc]
  exact congrArg ((x.fst.targetIso i.castSucc).hom ≫ ·) (f.fst.source_comm i.succ)

/-- The fixed comparison at time zero is the initial endpoint equation. -/
theorem initial_comm (f : x ⟶ y) :
    (F.map (f.fst.edge 0)).iso.hom.left ≫ (initialIso y).hom = (initialIso x).hom := by
  apply (cancel_epi (x.fst.sourceIso 0).hom).mp
  rw [← Category.assoc, ← f.fst.source_comm]
  simp only [initialIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  exact generalFixedPath_comparison f false

/-- The fixed comparison at the last time is the final endpoint equation. -/
theorem final_comm (f : x ⟶ y) :
    (F.map (f.fst.edge (Fin.last n))).iso.hom.right ≫ (finalIso y).hom = (finalIso x).hom := by
  simp only [finalIso, Iso.trans_hom]
  rw [← Category.assoc, f.fst.target_comm, Category.assoc]
  exact congrArg ((x.fst.targetIso (Fin.last n)).hom ≫ ·) (generalFixedPath_comparison f true)

/-- Recover each vertex comparison from a rule comparison. The internal vertices use
the target incidence of their preceding step. -/
def fromSteps (g : ∀ i, x.fst.edge i ⟶ y.fst.edge i) : ComparisonRows x y :=
  (Fin.cases
    ⟨x.fst.sourceIso 0 ≪≫
      (Arrow.leftFunc : Arrow C ⥤ C).mapIso (F.map (g 0)).iso ≪≫ (y.fst.sourceIso 0).symm⟩
    (fun i => ⟨(x.fst.targetIso i).symm ≪≫
      (Arrow.rightFunc : Arrow C ⥤ C).mapIso (F.map (g i)).iso ≪≫ y.fst.targetIso i⟩), g)

/-- The three displayed kinds of equations in Theorem E.6 suffice to reconstruct
the whole comparison, including all intermediate vertex components. -/
theorem fromSteps_compatible (g : ∀ i, x.fst.edge i ⟶ y.fst.edge i)
    (hl : ∀ i : Fin n, (F.map (g i.castSucc)).iso.hom.right ≫ (connection y i).hom =
      (connection x i).hom ≫ (F.map (g i.succ)).iso.hom.left)
    (ha : (F.map (g 0)).iso.hom.left ≫ (initialIso y).hom = (initialIso x).hom)
    (hb : (F.map (g (Fin.last n))).iso.hom.right ≫ (finalIso y).hom = (finalIso x).hom) :
    Compatible x y (fromSteps (x := x) (y := y) g) := by
  refine ⟨fun i => ?_, fun i => ?_, fun k => ?_⟩
  · cases i using Fin.cases with
    | zero =>
      change ((x.fst.sourceIso 0).hom ≫ (F.map (g 0)).iso.hom.left ≫
        (y.fst.sourceIso 0).inv) ≫ (y.fst.sourceIso 0).hom = _
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl
    | succ i =>
      apply (cancel_epi (x.fst.targetIso i.castSucc).hom).mp
      change (x.fst.targetIso i.castSucc).hom ≫
        ((x.fst.targetIso i.castSucc).inv ≫ (F.map (g i.castSucc)).iso.hom.right ≫
          (y.fst.targetIso i.castSucc).hom) ≫ (y.fst.sourceIso i.succ).hom = _
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
      exact (hl i).trans (Category.assoc _ _ _)
  · change (F.map (g i)).iso.hom.right ≫ (y.fst.targetIso i).hom =
      (x.fst.targetIso i).hom ≫ (x.fst.targetIso i).inv ≫
        (F.map (g i)).iso.hom.right ≫ (y.fst.targetIso i).hom
    rw [Iso.hom_inv_id_assoc]
  · cases k with
    | false =>
      apply (cancel_epi (x.fst.sourceIso 0).inv).mp
      change (x.fst.sourceIso 0).inv ≫
        ((x.fst.sourceIso 0).hom ≫ (F.map (g 0)).iso.hom.left ≫
          (y.fst.sourceIso 0).inv) ≫ (generalFixedIdentification y false).hom = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
      exact ha
    | true =>
      apply (cancel_epi (x.fst.targetIso (Fin.last n)).hom).mp
      change (x.fst.targetIso (Fin.last n)).hom ≫
        ((x.fst.targetIso (Fin.last n)).inv ≫ (F.map (g (Fin.last n))).iso.hom.right ≫
          (y.fst.targetIso (Fin.last n)).hom) ≫ (generalFixedIdentification y true).hom = _
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
      exact hb

/-- Theorem E.6 at positive length. The equations are necessary and sufficient for a
unique actual comparison having the given step components. -/
theorem existsUnique_comparison_iff (g : ∀ i, x.fst.edge i ⟶ y.fst.edge i) :
    (∃! f : x ⟶ y, ∀ i, f.fst.edge i = g i) ↔
      (∀ i : Fin n, (F.map (g i.castSucc)).iso.hom.right ≫ (connection y i).hom =
        (connection x i).hom ≫ (F.map (g i.succ)).iso.hom.left) ∧
      (F.map (g 0)).iso.hom.left ≫ (initialIso y).hom = (initialIso x).hom ∧
      (F.map (g (Fin.last n))).iso.hom.right ≫ (finalIso y).hom = (finalIso x).hom := by
  constructor
  · rintro ⟨f, hf, _⟩
    rw [← funext hf]
    exact ⟨connection_comm f, initial_comm f, final_comm f⟩
  · rintro ⟨hl, ha, hb⟩
    exact ⟨assembleHom _ (fromSteps_compatible g hl ha hb),
      fun _ => rfl, fun f hf => hom_ext_steps hf⟩

end Positive

end SHIGURE.TimedPaths
