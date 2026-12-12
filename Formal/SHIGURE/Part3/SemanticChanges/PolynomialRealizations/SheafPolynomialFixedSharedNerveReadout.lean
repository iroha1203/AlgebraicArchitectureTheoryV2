import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientLaws
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNerveCells

/-! # Recover the input functors and both comparisons from the nerve

## Implementation notes

The three equalities expand the action at the abstract category level. Their
common statement avoids reducing a concrete Grothendieck construction while
comparing the two functors on all chains in Theorem 7.7.
-/

universe b bh u v
noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared
open CategoryTheory Opposite SemanticChanges
variable {B : Type b} [Category.{bh} B]
variable (C : B → Type u) [∀ i, Category.{v} (C i)]
    (F : ∀ {i j : B}, (j ⟶ i) → (C i ⥤ C j))
    (unit : ∀ i : B, F (𝟙 i) ≅ 𝟭 (C i))
    (tower : ∀ {i j k : B} (f : j ⟶ i) (g : k ⟶ j), F f ⋙ F g ≅ F (g ≫ f))
    (assoc : ∀ {i j k l : B} (f : j ⟶ i) (g : k ⟶ j) (h : l ⟶ k) (X : C i),
      CoeffAssoc C (@F) (@tower) f g h X)
    (left : ∀ {i j : B} (f : j ⟶ i) (X : C i), CoeffLeft C (@F) unit (@tower) f X)
    (right : ∀ {i j : B} (f : j ⟶ i) (X : C i), CoeffRight C (@F) unit (@tower) f X)

local notation "P" => coeffAction C (@F) unit (@tower) (@assoc) (@left) (@right)

/-- Equality with the input functors and comparison maps, on all diagrams.
Readout for coeffAction in Theorem 7.7. Its hypotheses are the three laws
proved for the coefficient action of Construction 7.4. -/
def NerveReadsCoefficientAction (n : ℕ) : Prop :=
  (∀ {i j : B} (a : j ⟶ i), ((changeNerveFamily P n).map a.op.toLoc).toFunctor =
    changeNerveMap (F a) n) ∧
  (∀ i : B, Cat.Hom.toNatIso ((changeNerveFamily P n).mapId ⟨op i⟩) =
      changeNerveMapIso (unit i) n) ∧
  (∀ {i j k : B} (a : j ⟶ i) (b : k ⟶ j),
    (Cat.Hom.toNatIso ((changeNerveFamily P n).mapComp a.op.toLoc b.op.toLoc)).symm =
      changeNerveMapIso (tower a b) n)

/-- Original functors, units and towers act on the whole nerve.
Readout for coeffAction in Theorem 7.7. Its hypotheses are the three laws
proved for the coefficient action of Construction 7.4. -/
theorem nerveReadsCoefficientAction (n : ℕ) :
    NerveReadsCoefficientAction C (@F) unit (@tower) (@assoc) (@left) (@right) n :=
  ⟨fun _ => rfl, fun i => nerveFamily_unit P (op i) n,
    fun a b => nerveFamily_tower P a.op b.op n⟩

end SHIGURE.PolynomialRealizations.FixedShared
