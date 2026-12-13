import Formal.SHIGURE.Part3.SemanticChanges.RetainedSpecifiedPath
import Formal.SHIGURE.Part3.ConstrainedChanges.ExpandedEndpointTransport
import Mathlib.CategoryTheory.Types.Basic

/-! # Detecting a changed comparison on an inhabited path

## Implementation notes

The comparison is varied with all four actions and both evaluations
fixed. The evaluation for a supported target is the identity, hence
the same test also detects a change in the general path equation.
Changing only the source would leave two different path types.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.RetainedPathExample

open CategoryTheory SHIGURE.ConstrainedChanges TensorTheory.Specified.RawCompletion

/-- Use one theory to isolate the comparison in Theorem 7.7. -/
private abbrev Point := Discrete PUnit.{1}
/-- Theorem 7.7 detection fixture. The unique object of the discrete singleton supplies a vertex for
an identity path on which to test comparisons. -/
private abbrev point : Point := Discrete.mk PUnit.unit
/-- The constant family makes all changes of coefficients identities. -/
private abbrev family := ((Functor.const Point).obj (Cat.of Type)).toPseudoFunctor'
/-- Use identity for each of the four edges in this test. -/
private abbrev idMap := 𝟭 Type

/-- A retained square whose two routes act identically. -/
private def square : RetainedFamilyDiagram (FamilyComparison.identity family) (𝟙 point)
    idMap idMap idMap idMap (Iso.refl _) where
  source := idMap
  restricted := idMap
  changed := idMap
  target := idMap
  left := rfl
  bottom := rfl
  top := rfl
  right := rfl
  retained := fun _ => ⟨rfl, rfl⟩
  native := fun _ => ⟨rfl, rfl⟩

/-- Theorem 7.7 detection fixture. The constant Boolean functor admits a nontrivial natural swap
while all four actions in the square stay fixed. -/
private abbrev mark : Point ⥤ Type := (Functor.const Point).obj Bool

/-- The nontrivial permutation is natural for this constant functor. -/
private def swap : mark ≅ mark :=
  NatIso.ofComponents (fun _ =>
    Equiv.toIso (⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool))
    (by intro i j f; funext x; rfl)

/-- Theorem 7.7 path test. Lift the Boolean marking to degree one so the first vertex can
distinguish a swapped comparison from the identity. -/
private abbrev viewPath := changeNerveMap mark 1
/-- The single identity edge detects a change even at its first vertex. -/
private def input : ChangeNerveGroupoid Point 1 :=
  ⟨(Functor.const (Fin 2)).obj point⟩

/-- Theorem 7.7. For a constant Boolean chain the identity reads correctly.
Flipping the values changes the first vertex while preserving the types. -/
theorem detectsChangedPath :
    ReadsSupportedPath square 1 viewPath (T := viewPath) (Iso.refl _) (Iso.refl _) ∧
    ¬ ReadsSupportedPath square 1 viewPath (T := viewPath) (Iso.refl _) (changeNerveMapIso swap 1) := by
  constructor
  · unfold ReadsSupportedPath RetainedFamilyDiagram.ReadsPath
    apply Iso.ext
    apply NatTrans.ext
    funext X
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    funext x
    rfl
  · intro h
    unfold ReadsSupportedPath RetainedFamilyDiagram.ReadsPath at h
    have bad := congrArg (fun z => ((z.hom.app input).iso.app (0 : Fin 2)).hom false) h
    exact Bool.noConfusion (show true = false from bad)

/-- Theorem 7.7. The same pair also tests the general path equation
with both evaluation functors fixed, since the target is already a nerve. -/
theorem detectsChangedRawPath :
    RetainedFamilyDiagram.ReadsPath (T := 𝟭 _) (E := viewPath) square 1
      (Iso.refl viewPath) (Functor.associator viewPath (changeNerveMap idMap 1) (changeNerveMap idMap 1))
      (Functor.isoWhiskerRight (Iso.refl viewPath) (changeNerveMap idMap 1) ≪≫
        Functor.associator viewPath (changeNerveMap idMap 1) (changeNerveMap idMap 1)) ∧
    ¬ RetainedFamilyDiagram.ReadsPath (T := 𝟭 _) (E := viewPath) square 1
      (changeNerveMapIso swap 1) (Functor.associator viewPath (changeNerveMap idMap 1) (changeNerveMap idMap 1))
      (Functor.isoWhiskerRight (Iso.refl viewPath) (changeNerveMap idMap 1) ≪≫
        Functor.associator viewPath (changeNerveMap idMap 1) (changeNerveMap idMap 1)) :=
  detectsChangedPath

end SHIGURE.SemanticChanges.RetainedPathExample
