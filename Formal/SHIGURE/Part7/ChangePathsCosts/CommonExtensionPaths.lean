import Formal.SHIGURE.Part7.ChangePathsCosts.AdmissiblePathsCosts
import Formal.SHIGURE.Part7.ChangePathsCosts.CommonExtensionReducts
import Mathlib.CategoryTheory.Products.Basic

/-! # Appendix E.5: paths over a cospan with specified endpoint identifications

## Implementation notes

Use the endpoint pullback of Construction 8.8 to retain the two identifications as
well as the fixed vertices of Appendix E.5. A pair of existential lifting claims alone
would not determine which comparisons preserve these identifications.
-/

universe u e eh i

namespace SHIGURE.CommonExtension

open CategoryTheory SemanticChanges ConstrainedChanges AdmissiblePathsCosts

noncomputable section

variable {S T U : Theory.{u}} {E : Type e} [Groupoid.{eh} E] {I : Type i}

/-- Evaluate the first and last model of a fixed path in the extension by the
two contravariant functors. Any prescribed intermediate identifications remain
part of the domain and must still be respected by its comparisons. -/
def reductEndpoints (f : Interpretation S U) (g : Interpretation T U)
    (F : E ⥤ ChangeGroupoid (Model U)) (n : ℕ) (pos : I → Fin (n + 1)) (pin : I → Model U) :
    GeneralFixedPath F n pos pin ⥤ ModelGroupoid (Model S) × ModelGroupoid (Model T) :=
  generalFixedPathForget F n pos pin ⋙
    (generalPathSource F n ⋙ f.pullback.core).prod' (generalPathTarget F n ⋙ g.pullback.core)

/-- This second actual endpoint fiber fixes the external models in the two feet.
Its isomorphism data are additional to all the fixed data in the apex. -/
abbrev PathOver (f : Interpretation S U) (g : Interpretation T U)
    (F : E ⥤ ChangeGroupoid (Model U)) (n : ℕ) (pos : I → Fin (n + 1)) (pin : I → Model U)
    (A : Model S) (B : Model T) :=
  EndpointFiber (reductEndpoints f g F n pos pin) (⟨A⟩, ⟨B⟩)

section Fixed

variable {f : Interpretation S U} {g : Interpretation T U}
  {F : E ⥤ ChangeGroupoid (Model U)} {n : ℕ} {pos : I → Fin (n + 1)} {pin : I → Model U}
  {A : Model S} {B : Model T}

/-- Give the two identification isomorphisms independently, also for length zero. -/
def pathOver (x : GeneralFixedPath F n pos pin)
    (α : f.pullback.obj (x.fst.vertex 0).of ≅ A)
    (β : g.pullback.obj (x.fst.vertex (Fin.last n)).of ≅ B) :
    PathOver f g F n pos pin A B :=
  endpointFiberObj (reductEndpoints f g F n pos pin) (⟨A⟩, ⟨B⟩) x
    (Iso.prod (Core.isoMk α) (Core.isoMk β))

/-- The specified left identification as an ordinary model isomorphism. -/
def leftIso (x : PathOver f g F n pos pin A B) :
    f.pullback.obj (x.fst.fst.vertex 0).of ≅ A :=
  x.iso.hom.1.iso

/-- The specified right identification as an ordinary model isomorphism. -/
def rightIso (x : PathOver f g F n pos pin A B) :
    g.pullback.obj (x.fst.fst.vertex (Fin.last n)).of ≅ B :=
  x.iso.hom.2.iso

/-- Nonemptiness amounts to a single path and both actual external identifications.
The two preimages need not be the same lifted vertex when the length is positive. -/
theorem nonempty_iff :
    Nonempty (PathOver f g F n pos pin A B) ↔
      ∃ x : GeneralFixedPath F n pos pin,
        Nonempty (f.pullback.obj (x.fst.vertex 0).of ≅ A) ∧
        Nonempty (g.pullback.obj (x.fst.vertex (Fin.last n)).of ≅ B) := by
  constructor
  · rintro ⟨x⟩
    exact ⟨x.fst, ⟨leftIso x⟩, ⟨rightIso x⟩⟩
  · rintro ⟨x, ⟨α⟩, ⟨β⟩⟩
    exact ⟨pathOver x α β⟩

/-- A comparison preserves both external identifications after taking reducts. -/
theorem preserves_endpoints {x y : PathOver f g F n pos pin A B} (γ : x ⟶ y) :
    f.pullback.map (γ.fst.fst.vertex 0).iso.hom ≫ (leftIso y).hom = (leftIso x).hom ∧
      g.pullback.map (γ.fst.fst.vertex (Fin.last n)).iso.hom ≫ (rightIso y).hom =
        (rightIso x).hom := by
  let V := reductEndpoints f g F n pos pin
  let z : ModelGroupoid (Model S) × ModelGroupoid (Model T) := (⟨A⟩, ⟨B⟩)
  have h := endpointFiber_hom_condition V z γ
  exact ⟨congrArg (fun p : V.obj x.fst ⟶ z => p.1.iso.hom) h,
    congrArg (fun p : V.obj x.fst ⟶ z => p.2.iso.hom) h⟩

/-- Conversely, any pinned comparison commuting with the two external
identifications gives an arrow in the indicated fiber. -/
def pathOverHom {x y : PathOver f g F n pos pin A B} (γ : x.fst ⟶ y.fst)
    (hl : f.pullback.map (γ.fst.vertex 0).iso.hom ≫ (leftIso y).hom = (leftIso x).hom)
    (hr : g.pullback.map (γ.fst.vertex (Fin.last n)).iso.hom ≫ (rightIso y).hom =
      (rightIso x).hom) : x ⟶ y :=
  endpointFiberHom (reductEndpoints f g F n pos pin) (⟨A⟩, ⟨B⟩) γ (by
    apply CategoryTheory.Prod.hom_ext
    · exact Core.hom_ext hl
    · exact Core.hom_ext hr)

/-- The two reduct equations cut out exactly the Hom set over the external endpoints.
The ambient comparison already respects all specified vertices in the common theory. -/
def comparisonEquiv (x y : PathOver f g F n pos pin A B) :
    (x ⟶ y) ≃ {γ : x.fst ⟶ y.fst //
      f.pullback.map (γ.fst.vertex 0).iso.hom ≫ (leftIso y).hom = (leftIso x).hom ∧
      g.pullback.map (γ.fst.vertex (Fin.last n)).iso.hom ≫ (rightIso y).hom =
        (rightIso x).hom} where
  toFun γ := ⟨γ.fst, preserves_endpoints γ⟩
  invFun p := pathOverHom p.val p.property.1 p.property.2
  left_inv _ := CategoryTheory.Limits.CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  right_inv _ := Subtype.ext rfl

/-- The fixed identifications inside the common theory still commute. -/
theorem preserves_pins {x y : PathOver f g F n pos pin A B} (γ : x ⟶ y) (j : I) :
    (γ.fst.fst.vertex (pos j)).iso.hom ≫ (generalFixedIdentification y.fst j).hom =
      (generalFixedIdentification x.fst j).hom :=
  generalFixedPath_comparison γ.fst j

/-- Both actual endpoints have to lift through the corresponding leg of the cospan. -/
theorem lifts_of_path (x : PathOver f g F n pos pin A B) :
    f.pullback.essImage A ∧ g.pullback.essImage B :=
  ⟨⟨_, ⟨leftIso x⟩⟩, ⟨_, ⟨rightIso x⟩⟩⟩

end Fixed

variable (F : E ⥤ ChangeGroupoid (Model extension.theory))

/-- The same stationary vertex supports different external identifications. -/
def joinedStationary :
    PathOver leg leg F 0 (position 0) (fixed (lifted false) (lifted false))
      (joined false) (joined true) :=
  pathOver (stationary F (lifted false)) (eqToIso (pullback_lifted false)) liftedFlip

/-- Both given identifications can be read back from the same length-zero object. -/
theorem joinedStationary_identifications :
    leftIso (joinedStationary F) = eqToIso (pullback_lifted false) ∧
      rightIso (joinedStationary F) = liftedFlip := by
  constructor <;> apply Iso.ext <;> rfl

/-- No vertex of any path in the extension can represent the bad endpoint. -/
theorem no_vertex {n : ℕ} (x : GeneralChangePath F n) (k : Fin (n + 1)) :
    IsEmpty (leg.pullback.obj (x.vertex k).of ≅ separate) :=
  no_iso _

/-- A prescribed separated source prevents every length, including zero. -/
theorem no_from_separate (n : ℕ) (pos : I → Fin (n + 1)) (pin : I → Model extension.theory)
    (B : Model base) : IsEmpty (PathOver leg leg F n pos pin separate B) :=
  ⟨fun x => separate_not_mem_essImage (lifts_of_path x).1⟩

/-- The target obstruction is independent of the source endpoint. -/
theorem no_to_separate (n : ℕ) (pos : I → Fin (n + 1)) (pin : I → Model extension.theory)
    (A : Model base) : IsEmpty (PathOver leg leg F n pos pin A separate) :=
  ⟨fun x => separate_not_mem_essImage (lifts_of_path x).2⟩

end

end SHIGURE.CommonExtension
