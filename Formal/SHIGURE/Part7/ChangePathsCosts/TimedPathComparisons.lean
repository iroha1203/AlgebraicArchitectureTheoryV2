import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathReadback
import Mathlib.CategoryTheory.Types.Basic

/-! # All comparison components of a timed path (Theorem E.6)

## Implementation notes

The two products of candidate components are independent before checking the
squares. The conditions use the actual rule functor, its two endpoint maps,
and every external identification. The equations give precisely a morphism in
the categorical pullback of §8.4. Its singleton component is uniquely determined.
Consequently all groupoid operations can be read back component by component.
-/

namespace SHIGURE.TimedPaths

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges

universe c ch e eh j

variable {C : Type c} [Category.{ch} C] {E : Type e} [Groupoid.{eh} E]
    {J : Type j} {F : E ⥤ ChangeGroupoid C} {n : ℕ}
    {pos : J → Fin (n + 1)} {fixed : J → C}

section Rows

variable (x y : GeneralFixedPath F n pos fixed)

/-- Candidate comparisons at each vertex and step, before imposing the incidence equations. -/
abbrev ComparisonRows :=
  (∀ i, x.fst.vertex i ⟶ y.fst.vertex i) × (∀ i, x.fst.edge i ⟶ y.fst.edge i)

/-- Theorem E.6. The source and target incidence squares and the fixed comparison equations. -/
def Compatible (a : ComparisonRows x y) : Prop :=
  (∀ i : Fin n, (a.1 i.castSucc).iso.hom ≫ (y.fst.sourceIso i).hom =
    (x.fst.sourceIso i).hom ≫ (F.map (a.2 i)).iso.hom.left) ∧
  (∀ i : Fin n, (F.map (a.2 i)).iso.hom.right ≫ (y.fst.targetIso i).hom =
    (x.fst.targetIso i).hom ≫ (a.1 i.succ).iso.hom) ∧
  ∀ k, (a.1 (pos k)).iso.hom ≫ (generalFixedIdentification y k).hom =
    (generalFixedIdentification x k).hom

end Rows

namespace Examples

/-- A path of length zero needs no transformation rules. -/
def noRules : Discrete Empty ⥤ ChangeGroupoid Type :=
  Discrete.functor fun z => z.elim

/-- One fixed Boolean vertex with a specified identity identification. -/
def pinned : GeneralFixedPath noRules 0 (fun _ : Unit => 0) (fun _ => Bool) :=
  generalFixedPathObj noRules 0 _ _ (generalEmptyPath noRules ⟨Bool⟩) (fun _ => Iso.refl _)

/-- A genuine automorphism of the unstructured two-element carrier. -/
def swap : Bool ≅ Bool :=
  (show Bool ≃ Bool from ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩).toIso

/-- The identity passes, while the swap violates the fixed identification. -/
theorem compatible_pinned :
    Compatible pinned pinned (fun _ => 𝟙 _, fun i => i.elim0) ∧
      ¬ Compatible pinned pinned (fun _ => ⟨swap⟩, fun i => i.elim0) := by
  constructor
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun _ => rfl⟩
  · intro h
    exact Bool.false_ne_true (congrArg (fun f : Bool ⟶ Bool => f false) (h.2.2 ())).symm

end Examples

variable {x y z : GeneralFixedPath F n pos fixed}

/-- Read the two component families of a comparison of actual fixed paths. -/
def readHom (f : x ⟶ y) : ComparisonRows x y := (f.fst.vertex, f.fst.edge)

/-- Every actual comparison satisfies all of the primitive squares. -/
theorem readHom_compatible (f : x ⟶ y) : Compatible x y (readHom f) :=
  ⟨f.fst.source_comm, f.fst.target_comm, generalFixedPath_comparison f⟩

/-- The fixed comparison equations supply the remaining categorical pullback square. -/
def assembleHom (a : ComparisonRows x y) (h : Compatible x y a) : x ⟶ y :=
  endpointFiberHom (generalVertexEvaluation F n pos) ⟨Discrete.functor fixed⟩
    (show x.fst ⟶ y.fst from
      { vertex := a.1, edge := a.2, source_comm := h.1, target_comm := h.2.1 }) (by
        apply Core.hom_ext
        apply NatTrans.ext
        exact funext fun k => h.2.2 k.as)

/-- Every accepted entry is returned unchanged by assembling and reading. -/
theorem readHom_assemble (a : ComparisonRows x y) (h : Compatible x y a) :
    readHom (assembleHom a h) = a := rfl

/-- The comparison of the singleton pullback leg contributes no further choices. -/
theorem hom_ext {f g : x ⟶ y} (hv : ∀ i, f.fst.vertex i = g.fst.vertex i)
    (he : ∀ i, f.fst.edge i = g.fst.edge i) : f = g :=
  CategoricalPullback.hom_ext (GeneralChangePathHom.ext (funext hv) (funext he))
    (Subsingleton.elim _ _)

/-- Recover the original morphism with the actual fixed identifications. -/
theorem assembleHom_read (f : x ⟶ y) :
    assembleHom (readHom f) (readHom_compatible f) = f :=
  hom_ext (fun _ => rfl) (fun _ => rfl)

/-- Theorem E.6, all morphisms between the two chosen paths, including automorphisms. -/
def homEquiv (x y : GeneralFixedPath F n pos fixed) :
    {a : ComparisonRows x y // Compatible x y a} ≃ (x ⟶ y) where
  toFun a := assembleHom a.val a.property
  invFun f := ⟨readHom f, readHom_compatible f⟩
  left_inv a := Subtype.ext (readHom_assemble a.val a.property)
  right_inv := assembleHom_read

/-- Exact componentwise identity for path comparison tables. -/
theorem readHom_id (x : GeneralFixedPath F n pos fixed) :
    readHom (𝟙 x) = (fun i => 𝟙 (x.fst.vertex i), fun i => 𝟙 (x.fst.edge i)) := rfl

/-- Composition reads as the two families of componentwise composites. -/
theorem readHom_comp (f : x ⟶ y) (g : y ⟶ z) :
    readHom (f ≫ g) =
      (fun i => f.fst.vertex i ≫ g.fst.vertex i, fun i => f.fst.edge i ≫ g.fst.edge i) := rfl

/-- Inversion reads as actual componentwise groupoid inversion. -/
theorem readHom_inv (f : x ⟶ y) :
    readHom (Groupoid.inv f) =
      (fun i => Groupoid.inv (f.fst.vertex i), fun i => Groupoid.inv (f.fst.edge i)) := by
  have he : (Groupoid.inv f).fst = Groupoid.inv f.fst := by
    let B := generalFixedPathForget F n pos fixed
    change B.map (Groupoid.inv f) = Groupoid.inv (B.map f)
    simp only [Groupoid.inv_eq_inv, Functor.map_inv]
  unfold readHom
  rw [he]
  rfl

/-- At positive length all vertex comparison components are forced by the step components. -/
theorem hom_ext_steps {m : ℕ} {p : J → Fin (m + 1 + 1)}
    {x y : GeneralFixedPath F (m + 1) p fixed} {f g : x ⟶ y}
    (he : ∀ i, f.fst.edge i = g.fst.edge i) : f = g := by
  refine hom_ext (fun i => ?_) he
  apply Core.hom_ext
  cases i using Fin.cases with
  | zero =>
    let a : Fin (m + 1) := 0
    apply (cancel_mono (y.fst.sourceIso a).hom).mp
    change (f.fst.vertex a.castSucc).iso.hom ≫ _ = (g.fst.vertex a.castSucc).iso.hom ≫ _
    rw [f.fst.source_comm, g.fst.source_comm, he]
  | succ i =>
    apply (cancel_epi (x.fst.targetIso i).hom).mp
    rw [← f.fst.target_comm, ← g.fst.target_comm, he]

/-- With a fixed identification at length zero, its square determines the unique
possible vertex comparison. A second identification can rule this comparison out. -/
theorem hom_ext_zero {p : J → Fin 1} (k : J)
    {x y : GeneralFixedPath F 0 p fixed} (f g : x ⟶ y) : f = g := by
  refine hom_ext (fun i => ?_) (fun i => i.elim0)
  rw [@Subsingleton.elim (Fin 1) _ i (p k)]
  apply Core.hom_ext
  apply (cancel_mono (generalFixedIdentification y k).hom).mp
  rw [generalFixedPath_comparison f, generalFixedPath_comparison g]

end SHIGURE.TimedPaths
