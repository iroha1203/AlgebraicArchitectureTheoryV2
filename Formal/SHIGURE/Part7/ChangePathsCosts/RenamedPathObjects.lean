import Formal.SHIGURE.Part7.ChangePathsCosts.PrimitiveRenaming

/-! # Renaming each component of a finite fixed path (Proposition E.7)

## Implementation notes

The primitive state comparison names already include every connection
isomorphism. Their incidence types change by the two specified endpoint
identifications. Changing those endpoints by composition is a bijection.
Consequently we recover the entire tuple in both directions, even at a
repeated fixed position or with no steps. This prevents collapsing the two
external identifications into a single statement about the endpoint objects.
-/

namespace SHIGURE.PathCostComparison.Renaming

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges SHIGURE.TimedPaths

universe u v w z c ch d dh j

section Bijections

variable {A : Type u} [Groupoid.{v} A] {x y z : A}

/-- Change the right endpoint of a comparison, with inverse given by cancellation. -/
def post (e : y ⟶ z) : (x ⟶ y) ≃ (x ⟶ z) where
  toFun a := a ≫ e
  invFun a := a ≫ Groupoid.inv e
  left_inv a := by simp
  right_inv a := by simp

/-- Change the left endpoint of a comparison. -/
def pre (e : z ⟶ x) : (x ⟶ y) ≃ (z ⟶ y) where
  toFun a := e ≫ a
  invFun a := Groupoid.inv e ≫ a
  left_inv a := by simp
  right_inv a := by simp

/-- The model groupoid has one object for each model. -/
def coreObjects (C : Type c) : C ≃ Core C :=
  ⟨Core.mk, Core.of, fun _ => rfl, fun _ => rfl⟩

/-- Connection isomorphisms are precisely morphisms in the model groupoid. -/
def coreArrows {C : Type c} [Category.{ch} C] (a b : ModelGroupoid C) :
    (a.of ≅ b.of) ≃ (a ⟶ b) :=
  ⟨CoreHom.mk, CoreHom.iso, fun _ => rfl, fun _ => rfl⟩

end Bijections

variable {C : Type c} [Category.{ch} C] {D : Type d} [Category.{dh} D]
    {E : Type u} [Groupoid.{v} E] {V : Type w} [Groupoid.{z} V]
    {F : E ⥤ ChangeGroupoid C} {H : V ⥤ ChangeGroupoid D}
    (R : Renaming F H)

/-- The bijection on the actual names of the models. -/
def vertex : C ≃ D :=
  (coreObjects C).trans (R.states.obj.trans (coreObjects D).symm)

/-- Bijection of the source incidence slots at a specified state and step. -/
def sourceSlot (a : C) (e : E) :
    (a ≅ (F.obj e).of.left) ≃ (R.vertex a ≅ (H.obj (R.steps.obj e)).of.left) :=
  (coreArrows ⟨a⟩ ((F ⋙ source C).obj e)).trans
    ((R.states.arrows _ _).trans ((post (R.src e)).trans (coreArrows _ _).symm))

/-- Bijection of the target incidence slots at the specified rule and next state. -/
def targetSlot (e : E) (a : C) :
    ((F.obj e).of.right ≅ a) ≃ ((H.obj (R.steps.obj e)).of.right ≅ R.vertex a) :=
  (coreArrows ((F ⋙ target C).obj e) ⟨a⟩).trans
    ((R.states.arrows _ _).trans ((pre (R.tgt e)).trans (coreArrows _ _).symm))

/-- The fixed identification changes by its specified external comparison, independently
of those at every other time. -/
def fixedSlot (x a : C) (b : D) (δ : R.states.obj ⟨a⟩ ⟶ Core.mk b) :
    (x ≅ a) ≃ (R.vertex x ≅ b) :=
  (coreArrows (Core.mk x) (Core.mk a)).trans
    ((R.states.arrows _ _).trans ((post δ).trans (coreArrows _ _).symm))

variable {J : Type j} {n : ℕ} (pos : J → Fin (n + 1)) (a : J → C) (b : J → D)
    (δ : ∀ k, R.states.obj ⟨a k⟩ ⟶ Core.mk (b k))

/-- Apply the state and rule bijections and then the appropriate incidence bijection
at each index. All inverses are the original inverse name changes. -/
def tuples : Rows F n pos a ≃ Rows H n pos b :=
  Equiv.sigmaCongr (Equiv.piCongrRight fun _ => R.vertex) fun v =>
    Equiv.sigmaCongr (Equiv.piCongrRight fun _ => R.steps.obj) fun r =>
      Equiv.prodCongr (Equiv.piCongrRight fun i => R.sourceSlot (v i.castSucc) (r i))
        (Equiv.prodCongr (Equiv.piCongrRight fun i => R.targetSlot (r i) (v i.succ))
          (Equiv.piCongrRight fun k => R.fixedSlot (v (pos k)) (a k) (b k) (δ k)))

/-- Proposition E.7. The reconstructed map on actual fixed paths has an inverse on
objects before taking any quotient by isomorphism. -/
def paths : GeneralFixedPath F n pos a ≃ GeneralFixedPath H n pos b :=
  (rowsEquiv F n pos a).symm.trans
    ((R.tuples pos a b δ).trans (rowsEquiv H n pos b))

variable (x y : GeneralFixedPath F n pos a)

/-- Every state is renamed at its original time. -/
theorem paths_vertex (i : Fin (n + 1)) :
    (R.paths pos a b δ x).fst.vertex i = R.states.obj (x.fst.vertex i) := rfl

/-- The original witness remains at its original step. -/
theorem paths_edge (i : Fin n) :
    (R.paths pos a b δ x).fst.edge i = R.steps.obj (x.fst.edge i) := rfl

/-- The source identification includes exactly the supplied change of endpoint. -/
theorem paths_source (i : Fin n) :
    (R.paths pos a b δ x).fst.sourceIso i =
      (R.states.map (show x.fst.vertex i.castSucc ⟶ (F ⋙ source C).obj (x.fst.edge i)
        from ⟨x.fst.sourceIso i⟩) ≫ R.src (x.fst.edge i)).iso := rfl

/-- The target incidence uses its own orientation. -/
theorem paths_target (i : Fin n) :
    (R.paths pos a b δ x).fst.targetIso i =
      (R.tgt (x.fst.edge i) ≫ R.states.map (show
        (F ⋙ target C).obj (x.fst.edge i) ⟶ x.fst.vertex i.succ
        from ⟨x.fst.targetIso i⟩)).iso := rfl

/-- The individual fixed isomorphism is transported even when two positions coincide. -/
theorem paths_pin (k : J) :
    generalFixedIdentification (R.paths pos a b δ x) k =
      (R.states.map (show x.fst.vertex (pos k) ⟶ Core.mk (a k)
        from ⟨generalFixedIdentification x k⟩) ≫ δ k).iso := rfl

/-- Apply the primitive comparison bijections at each state and rule. Whether the
candidate satisfies the naturality equations is proved separately. -/
def comparisonRows : ComparisonRows x y ≃
    ComparisonRows (R.paths pos a b δ x) (R.paths pos a b δ y) :=
  Equiv.prodCongr (Equiv.piCongrRight fun i => R.states.arrows (x.fst.vertex i) (y.fst.vertex i))
    (Equiv.piCongrRight fun i => R.steps.arrows (x.fst.edge i) (y.fst.edge i))

end SHIGURE.PathCostComparison.Renaming
