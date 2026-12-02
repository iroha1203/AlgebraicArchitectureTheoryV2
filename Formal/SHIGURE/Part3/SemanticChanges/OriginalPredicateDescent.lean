import Formal.SHIGURE.Part3.SemanticChanges.StageValueSemantics
import Formal.SHIGURE.Part3.SemanticChanges.ActualPrimitivePredicates
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTranslationDiagrams
import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi

/-!
# Presentations of an original predicate on its actual input

A formula read in the input of a source declaration has a specified sieve
of generalized inputs. Its displayed representatives give the same
subobject. Two displayed domains can also be compared on an ordered
word when each of their universal inputs lifts to that word on a local
strong epimorphism.
-/

open CategoryTheory CategoryTheory.Limits

namespace SHIGURE.SemanticChanges.ProgramTerm.StageValue

open ActualPrimitivePredicate

variable {D : Type*} [Category* D] {W X Y Z : D}

/-- The generalized inputs contained in a displayed actual predicate. -/
def monoSieve (m : MonoOver X) : Sieve X where
  arrows _ x := Factors x m
  downward_closed h k := by
    obtain ⟨j, rfl⟩ := h
    exact ⟨k ≫ j, Category.assoc _ _ _⟩

/-- A named primitive domain or relation presents its own factorization sieve. -/
def monoPresentation (m : MonoOver X) : DomainPresentation (monoSieve m) where
  mono := m
  generic := ⟨𝟙 _, Category.id_comp _⟩
  factor _ hx := hx

namespace DomainPresentation

/-- Membership in the original predicate agrees with factorization at every stage. -/
theorem mem_iff {s : Sieve X} (c : DomainPresentation s) (x : Z ⟶ X) :
    s x ↔ Factors x c.mono := by
  refine ⟨c.factor x, ?_⟩
  rintro ⟨j, rfl⟩
  exact s.downward_closed c.generic j

/-- The identity input presents the truth predicate. -/
def truth (X : D) : DomainPresentation (⊤ : Sieve X) where
  mono := MonoOver.mk (𝟙 X)
  generic := by exact True.intro
  factor x _ := ⟨x, Category.comp_id _⟩

/-- Two representatives of one original formula are isomorphic over its input. -/
noncomputable def identify {s : Sieve X} (c c' : DomainPresentation s) :
    PredicateIdentification c.mono c'.mono := by
  apply Classical.choice
  obtain ⟨i, hi⟩ := c'.factor c.mono.arrow c.generic
  obtain ⟨j, hj⟩ := c.factor c'.mono.arrow c'.generic
  have hij : i ≫ j = 𝟙 _ := (cancel_mono c.mono.arrow).mp (by
    rw [Category.assoc, hj, hi, Category.id_comp])
  have hji : j ≫ i = 𝟙 _ := (cancel_mono c'.mono.arrow).mp (by
    rw [Category.assoc, hi, hj, Category.id_comp])
  exact ⟨⟨⟨i, j, hij, hji⟩, hi⟩⟩

/-- Pull back the displayed representative along the actual input comparison. -/
noncomputable def pull {s : Sieve Y} (c : DomainPresentation s) (f : X ⟶ Y)
    [HasPullback f c.mono.arrow] : DomainPresentation (s.pullback f) where
  mono := MonoOver.mk (pullback.fst f c.mono.arrow)
  generic := by
    change s (pullback.fst f c.mono.arrow ≫ f)
    rw [pullback.condition]
    exact s.downward_closed c.generic _
  factor x hx := by
    obtain ⟨j, hj⟩ := c.factor (x ≫ f) hx
    exact ⟨pullback.lift x j hj.symm, pullback.lift_fst _ _ _⟩

end DomainPresentation

/-- This selected generalized input lifts to the word after a strong epimorphism. -/
def WordLift (a : W ⟶ X) (x : Z ⟶ X) : Prop :=
  ∃ (U : D) (e : U ⟶ Z) (w : U ⟶ W), StrongEpi e ∧ e ≫ x = w ≫ a

/-- Word-level containment gives containment of the original monos when the
universal input of the first mono lifts locally to the word. -/
theorem below_of_word (a : W ⟶ X) (m n : MonoOver X) (cover : WordLift a m.arrow)
    (word : ∀ {U : D} (w : U ⟶ W), Factors (w ≫ a) m → Factors (w ≫ a) n) :
    Below m n := by
  obtain ⟨U, e, w, he, hw⟩ := cover
  letI : StrongEpi e := he
  obtain ⟨j, hj⟩ := word w ⟨e, hw⟩
  let sq : CommSq j e n.arrow m.arrow := ⟨hj.trans hw.symm⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- Use a word calculation to select a different displayed mono for the
already specified source predicate. Only the two indicated inputs need
local lifts. The ambient epi alone need not detect subobjects. -/
def presentationFromWord {s : Sieve X} (source : DomainPresentation s) (a : W ⟶ X)
    (m : MonoOver X) (sourceCover : WordLift a source.mono.arrow) (candidateCover : WordLift a m.arrow)
    (word : ∀ {U : D} (w : U ⟶ W), s (w ≫ a) ↔ Factors (w ≫ a) m) :
    DomainPresentation s where
  mono := m
  generic := by
    obtain ⟨j, hj⟩ := below_of_word a m source.mono candidateCover
      (fun w hw => (source.mem_iff _).mp ((word w).mpr hw))
    rw [← hj]
    exact s.downward_closed source.generic j
  factor x hx := by
    obtain ⟨j, hj⟩ := source.factor x hx
    obtain ⟨i, hi⟩ := below_of_word a source.mono m sourceCover
      (fun w hw => (word w).mp ((source.mem_iff _).mpr hw))
    exact ⟨j ≫ i, by rw [Category.assoc, hi, hj]⟩

end SHIGURE.SemanticChanges.ProgramTerm.StageValue
