import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticLawNames

/-! # Interpreting named Laws on supported contexts

Weakening and type checking are syntactic. The two model preservation
properties follow from the same derivation, including when only the
Law selection changes and the original declaration context stays fixed.
-/

universe u j v
noncomputable section
namespace SHIGURE.PolynomialRealizations.ContextEquations

open CategoryTheory SemanticChanges DeclarationContext ArithmeticTheory

variable {J : Type j} [Category.{v} J] {k : Type u}
  {D : SetTheory.ChosenInterpretations.{u} J}
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  (L : ContextEquations k D)

/-- Select exactly the remaining names and their actual equations. -/
def atIndex (C : L.Context) (i : J) : ArithmeticTheory k :=
  ⟨(ContextFamilies.chosenTheory D (L.base C)).obj i, L.index C i, L.equation C i⟩

/-- Use the original restricted representative of Setting 7.1. -/
def arrow (C : L.Context) {i t : J} (f : i ⟶ t) :
    (L.atIndex C i).theory ⟶ (L.atIndex C t).theory :=
  (ContextFamilies.chosenTheory D (L.base C)).map f

/-- The underlying theory only sees the first coordinate. -/
def inclusion {C E : L.Context} (e : C ≤ E) (i : J) :
    (L.atIndex C i).theory ⟶ (L.atIndex E i).theory :=
  (ContextFamilies.contextTheory (D.presentation i)).map (homOfLE (L.leBase e i))

/-- The arrow reads the retained primitive translation. -/
theorem arrow_eq (C : L.Context) {i t : J} (f : i ⟶ t) :
    L.arrow C f = ObjectProperty.homMk
      (Theory.ofInterpretation ((L.base C).property.representative f).restrictedInterpretation) := rfl

/-- The inclusion uses the native declaration translation. -/
theorem inclusion_eq {C E : L.Context} (e : C ≤ E) (i : J) :
    L.inclusion e i = ObjectProperty.homMk
      (Theory.ofInterpretation (SetTheory.contextInterpretation (L.leBase e i))) := rfl

/-- A typed lookup must use this exact name. -/
def Entry (C : L.Context) (i : J) (a : L.Name i)
    (e : ArithmeticEquation k (L.atIndex C i).theory.obj.signature) : Prop :=
  ∃ ha : a ∈ C.val.2 i, L.equation C i ⟨a, ha⟩ = e

/-- The presentation must give the same syntax under inclusion and a well-typed
fixed derivation of the translated equation. Neither field refers to models. -/
structure Supported : Prop where
  weaken : ∀ {C E : L.Context} (e : C ≤ E) (i : J) (a : L.index C i),
    L.equation E i (L.retain e i a) = imageLaw (S := L.atIndex C i) (T := L.atIndex E i)
      (SetTheory.contextInterpretation (L.leBase e i)) a
  check : ∀ (C : L.Context) {i t : J} (f : i ⟶ t) (a : L.index C i),
    LawTree.Checks ((L.base C).val t) (L.Entry C t) (L.tree f a.val)
      (imageLaw (S := L.atIndex C i) (T := L.atIndex C t)
        ((L.base C).property.representative f).restrictedInterpretation a)

variable [CommRing k] (h : L.Supported)

include h in
/-- Soundness of the selected tree gives both model actions. -/
theorem acts (C : L.Context) {i t : J} (f : i ⟶ t) :
    Permitted (S := L.atIndex C i) (T := L.atIndex C t) (L.arrow C f) := by
  rw [arrow_eq]
  apply permitted_of_consequence
  intro A _ M valid a
  apply (h.check C f a).sound M
  intro b hb e he
  obtain ⟨_, rfl⟩ := he
  exact valid ⟨b, (C.property.2 f a.val a.property).1 hb⟩

include h in
/-- The same retained Law witnesses permission of the declaration reduct. -/
theorem keeps {C E : L.Context} (e : C ≤ E) (i : J) :
    Permitted (S := L.atIndex C i) (T := L.atIndex E i) (L.inclusion e i) := by
  rw [inclusion_eq]
  apply permitted_of_listed
  exact fun a => ⟨L.retain e i a, h.weaken e i a⟩

/-- Keep each original index, even for coincident translations. -/
def chosen (C : L.Context) : J ⥤ ArithmeticTheory k where
  obj := L.atIndex C
  map f := ⟨L.arrow C f, L.acts h C f⟩
  map_id i := Subtype.ext ((ContextFamilies.chosenTheory D (L.base C)).map_id i)
  map_comp f g := Subtype.ext ((ContextFamilies.chosenTheory D (L.base C)).map_comp f g)

/-- Even an inclusion changing only the Law names acts on the theory family. -/
def restrictions (i : J) : L.Context ⥤ ArithmeticTheory k where
  obj C := L.atIndex C i
  map e := ⟨L.inclusion (leOfHom e) i, L.keeps h (leOfHom e) i⟩
  map_id C := Subtype.ext ((L.projection ⋙ D.contextEvaluation i ⋙
    ContextFamilies.contextTheory (D.presentation i)).map_id C)
  map_comp f g := Subtype.ext ((L.projection ⋙ D.contextEvaluation i ⋙
    ContextFamilies.contextTheory (D.presentation i)).map_comp f g)

end SHIGURE.PolynomialRealizations.ContextEquations
