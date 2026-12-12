import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedCommaPair
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedContextRows
import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveStrictPasting

/-! # Repeated restriction of a single pair of supported Set contexts

## Implementation notes

Theorem 7.6 uses inclusions of the two declaration contexts separately.
Names supplied at the intermediate stage must agree with both restrictions
but a family of chosen translations is unnecessary. This lets the same
model categories occur literally on both sides of the composition law.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.NativeSetFixedTheory.ContextPair

open CategoryTheory SetTheory DeclarationContext NativeSetTotalConsumers LiteralMixed FixedPrimitiveChange

variable {K : Signature.{u}} {P Q : PrimitivePresentation.{u}}
  {U V W : DeclarationContext P} {X Y Z : DeclarationContext Q}
  {I : Interpretation P.theory Q.theory}

variable (D : Structure K) {a : Subsignature K (Selected.signature U)}
  {b : Subsignature K (Selected.signature V)} {c : Subsignature K (Selected.signature W)}

/-- Theorem 7.6. Read the existing restriction at the named endpoint. -/
def restrictNamed (h : U ≤ V) (p : retainedContextNames h a = b) :
    FixedModel (Selected.theory V) b D ⥤ FixedModel (Selected.theory U) a D := by
  subst b
  exact retainedContextFixedRestriction h a D

/-- The original declaration restriction at the given named endpoints. -/
theorem restrictNamed_forget (h : U ≤ V) (p : retainedContextNames h a = b) :
    restrictNamed D h p ⋙ FixedModel.forget = FixedModel.forget ⋙ Selected.modelRestriction h := by
  subst b
  exact retainedContextFixedRestriction_forget h a D

/-- Equality of the original model functors reflects equality of restrictions. -/
private theorem reflectNamed {C : Type*} [Category* C]
    {L M : C ⥤ FixedModel (Selected.theory U) a D}
    (same : L ⋙ FixedModel.forget = M ⋙ FixedModel.forget) : L = M := by
  have ext {A B : FixedModel (Selected.theory U) a D} (e : A.model = B.model) : A = B := by
    cases A
    cases B
    cases e
    rfl
  exact reflectFixedActions (FixedModel.forget (T := Selected.theory U) (names := a) (data := D))
    (fun _ _ h => ext h) same

/-- The identity inclusion preserves all named models and maps. -/
theorem restrictNamed_id :
    restrictNamed D (le_refl U) (retainedContextNames_id U a) = 𝟭 _ := by
  apply reflectNamed
  rw [restrictNamed_forget, Selected.modelRestriction_id, Functor.comp_id, Functor.id_comp]

/-- Retaining a name twice gives the original name at the largest context. -/
theorem namesTrans (h : U ≤ V) (g : V ≤ W)
    (p : retainedContextNames h a = b) (q : retainedContextNames g b = c) :
    retainedContextNames (h.trans g) a = c :=
  (retainedContextNames_comp h g a).trans ((congrArg (retainedContextNames g) p).trans q)

/-- Composition on the fixed models and all maps follows the native inclusion. -/
theorem restrictNamed_comp (h : U ≤ V) (g : V ≤ W)
    (p : retainedContextNames h a = b) (q : retainedContextNames g b = c) :
    restrictNamed D g q ⋙ restrictNamed D h p = restrictNamed D (h.trans g) (namesTrans h g p q) := by
  apply reflectNamed
  rw [Functor.assoc, restrictNamed_forget, ← Functor.assoc, restrictNamed_forget,
    Functor.assoc, Selected.modelRestriction_comp, restrictNamed_forget]

end SHIGURE.SemanticChanges.NativeSetFixedTheory.ContextPair
