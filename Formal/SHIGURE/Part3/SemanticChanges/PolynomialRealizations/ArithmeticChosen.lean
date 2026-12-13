import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticLawNames
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticExtension
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticRepresentative
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticWeakening

/-! # Interpreting named Laws on supported contexts

Check a fixed tree once in the original signature. To use it in a smaller
context, extend only the primitive operations. The value lemmas compare
both selections on every assignment, so the proof only reads the original
leaves and needs no evidence for omitted Laws or additional comparisons.
-/

universe u j v
noncomputable section
namespace SHIGURE.PolynomialRealizations.ContextEquations

open CategoryTheory SemanticChanges DeclarationContext ArithmeticTheory ArithmeticSupport

attribute [local instance] theoryRel theoryPartial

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

/-- A leaf must name this very equation of the original signature. -/
def Entry (i : J) (a : L.Name i) (e : ArithmeticEquation k (D.presentation i).signature) : Prop :=
  L.law i a = e

/-- The original equation translated by the fixed primitive representative. -/
def translated {i t : J} (f : i ⟶ t) (a : L.Name i) :
    ArithmeticEquation k (D.presentation t).signature :=
  ⟨(L.law i a).1.map (D.rep f).onSort, (D.rep f).onSort (L.law i a).2.1,
    translateArithmeticLaw (D.rep f) (L.law i a).2.2⟩

/-- A single typed derivation per original arrow and original Law name. -/
structure Supported : Prop where
  check : ∀ {i t : J} (f : i ⟶ t) (a : L.Name i),
    LawTree.Checks (L.Entry t) (L.tree f a) (L.translated f a)

omit [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial] in
/-- Selection at either end detects precisely the original Law on matching carriers. -/
theorem matches_iff (C : L.Context) (i : J) (a : L.index C i)
    {A : Structure (D.presentation i).signature}
    {B : Structure (Selected.signature ((L.base C).val i))}
    {M : CarrierArithmetic k A} {N : CarrierArithmetic k B}
    {e : Selected.CarrierEquiv ((L.base C).val i) A.carrier B.carrier} (m : Matches M N e) :
    M.Satisfies (L.law i a.val).2.2 ↔ N.Satisfies (L.equation C i a).2.2 :=
  m.satisfies _ ((support_le_iff _).mp (C.property.1 i a.val a.property))

variable [CommRing k] (h : L.Supported)

include h in
/-- Soundness of the selected tree gives both model actions. -/
theorem acts (C : L.Context) {i t : J} (f : i ⟶ t) :
    Permitted (S := L.atIndex C i) (T := L.atIndex C t) (L.arrow C f) := by
  rw [arrow_eq]
  apply permitted_of_consequence
  intro B _ N valid a
  obtain ⟨A, M, e, m⟩ := exists_extension (U := (L.base C).val t) N
  let r := (L.base C).property.representative f
  apply (raw_satisfies r.restrictedInterpretation N (L.equation C i a).2.2).mpr
  apply (L.matches_iff C i a (m.representative r)).mp
  apply (raw_satisfies (D.rep f) M (L.law i a.val).2.2).mp
  apply (h.check f a.val).sound M
  intro b hb l he
  change L.law t b = l at he
  subst l
  let j : L.index C t := ⟨b, (C.property.2 f a.val a.property).1 hb⟩
  exact (L.matches_iff C t j m).mpr (valid j)

/-- The same original equation is read through both inclusions. This does not
require the chosen theory translations to be well typed. -/
theorem keeps {C E : L.Context} (e : C ≤ E) (i : J) :
    Permitted (S := L.atIndex C i) (T := L.atIndex E i) (L.inclusion e i) := by
  rw [inclusion_eq]
  apply permitted_of_consequence
  intro B _ N valid a
  obtain ⟨A, M, p, m⟩ := exists_extension (U := (L.base E).val i) N
  apply (raw_satisfies (SetTheory.contextInterpretation (L.leBase e i)) N
    (L.equation C i a).2.2).mpr
  apply (L.matches_iff C i a (m.weaken (L.leBase e i))).mp
  exact (L.matches_iff E i (L.retain e i a) m).mpr (valid (L.retain e i a))

/-- Keep each original index, even for coincident translations. -/
def chosen (C : L.Context) : J ⥤ ArithmeticTheory k where
  obj := L.atIndex C
  map f := ⟨L.arrow C f, L.acts h C f⟩
  map_id i := Subtype.ext ((ContextFamilies.chosenTheory D (L.base C)).map_id i)
  map_comp f g := Subtype.ext ((ContextFamilies.chosenTheory D (L.base C)).map_comp f g)

/-- Even an inclusion changing only the Law names acts on the theory family. -/
def restrictions (i : J) : L.Context ⥤ ArithmeticTheory k where
  obj C := L.atIndex C i
  map e := ⟨L.inclusion (leOfHom e) i, L.keeps (leOfHom e) i⟩
  map_id C := Subtype.ext ((L.projection ⋙ D.contextEvaluation i ⋙
    ContextFamilies.contextTheory (D.presentation i)).map_id C)
  map_comp f g := Subtype.ext ((L.projection ⋙ D.contextEvaluation i ⋙
    ContextFamilies.contextTheory (D.presentation i)).map_comp f g)

end SHIGURE.PolynomialRealizations.ContextEquations
