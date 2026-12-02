import Formal.SHIGURE.Part3.SemanticChanges.ActualPrimitivePredicates
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTranslationDiagrams

/-!
# Values and inverse images on two presentations of an ordered input

In Construction 7.5 a total arrow on a presented input is determined by
its values after the ordered presentation. Predicates use inverse images
along an input comparison and partial values keep that very same domain.
-/

open CategoryTheory

universe u v w t₀ t₁ h d

namespace SHIGURE.SemanticChanges.CanonicalPrimitive

namespace WordDescent

variable {C : Type*} [Category* C] {W X Y V : C}

/-- A translated total value, descended on its own actual input. -/
structure Value (a : W ⟶ X) (b : W ⟶ Y) (v : Y ⟶ V) where
  value : X ⟶ V
  factors : a ≫ value = b ≫ v

/-- The ordered presentation determines the descended value uniquely. -/
theorem Value.unique {a : W ⟶ X} [Epi a] {b : W ⟶ Y} {v : Y ⟶ V}
    (p q : Value a b v) : p.value = q.value :=
  (cancel_epi a).mp (p.factors.trans q.factors.symm)

/-- The actual inverse image along an input map compatible with the ordered
positions. The lift to the specified target domain is unique by monicity. -/
structure Along (a : W ⟶ X) (b : W ⟶ Y) (q : MonoOver Y) where
  input : X ⟶ Y
  ordered : a ≫ input = b
  predicate : MonoOver X
  lift : predicate.obj.left ⟶ q.obj.left
  over : lift ≫ q.arrow = predicate.arrow ≫ input
  inverseImage : ActualPrimitivePredicate.InverseImage input q predicate

/-- A selected predicate transported along the realized input map, keeping
the target domain object when the input comparison is an isomorphism. -/
inductive Predicate (a : W ⟶ X) (b : W ⟶ Y) (q : MonoOver Y)
  | identified (e : X ≅ Y) (ordered : a ≫ e.hom = b)
  | along (data : Along a b q)

variable {a : W ⟶ X} {b : W ⟶ Y} {q : MonoOver Y}

/-- The descended predicate on the presented source input. -/
noncomputable def Predicate.read : Predicate a b q → MonoOver X
  | .identified e _ => reindexPredicate e.symm q
  | .along data => data.predicate

/-- Compare a partial value on exactly the identified or pulled-back domain. -/
def Predicate.ReadsValue (v : q.obj.left ⟶ V) :
    (p : Predicate a b q) → (p.read.obj.left ⟶ V) → Prop
  | .identified _ _, f => f = v
  | .along data, f => f = data.lift ≫ v

/-- Descended partial primitive, with its value indexed by the exact
predicate used for its domain. -/
structure Guarded (a : W ⟶ X) (b : W ⟶ Y) (q : MonoOver Y) (v : q.obj.left ⟶ V) where
  domain : Predicate a b q
  value : domain.read.obj.left ⟶ V
  reads : domain.ReadsValue v value

end WordDescent

variable {S T : Theory.{u}} {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁}
variable {r₀ : StructureRule.{u,v,w,t₀,h,d} S.signature C O₀}
variable {r₁ : StructureRule.{u,v,w,t₁,h,d} T.signature C O₁}

/-- The target input quotient in the common frame, with the ordered word
expressed at the original source sort positions. -/
def targetWord (frame : primitiveRuleFrame r₁ = primitiveRuleFrame r₀)
    (σ : S.signature.SortType → T.signature.SortType) (B : O₁) (Γ : List S.signature.SortType) :=
  eqToHom (((PrimitiveRuleFrame.cast_word frame ((Γ.map σ).map (r₁.carrier B))).trans
    (congrArg (orderedCarrierWord r₀) (List.map_map (f := σ) (g := r₁.carrier B) (l := Γ)))).symm) ≫
    (PrimitiveRuleFrame.castFunctor frame).map (orderedInputPresentation r₁ (Γ.map σ) (r₁.carrier B))

/-- Express a selected value in the common mode frame at its declared result sort. -/
def framedValue (frame : primitiveRuleFrame r₁ = primitiveRuleFrame r₀)
    (B : O₁) {X : r₁.Ambient} {s : T.signature.SortType} (f : X ⟶ r₁.view.obj (r₁.carrier B s)) :=
  (PrimitiveRuleFrame.castFunctor frame).map f ≫ eqToHom (PrimitiveRuleFrame.cast_view frame (r₁.carrier B s))

/-- Values used by descent after the individual program meanings have been
established, including the displayed domain object of the partial value. -/
structure SelectedPrimitiveValues (r : StructureRule.{u,v,w,t₁,h,d} T.signature C O₁)
    (i : Interpretation S T) (B : O₁) where
  total (f : S.signature.Total) :
    (r.input ((S.signature.totalArity f).inputs.map i.onSort)).obj (r.carrier B) ⟶
      r.view.obj (r.carrier B (i.onSort (S.signature.totalArity f).output))
  quantity (q : S.signature.Quantity) :
    (r.input ((S.signature.quantityArity q).inputs.map i.onSort)).obj (r.carrier B) ⟶
      r.view.obj (r.carrier B (i.onSort (S.signature.quantityArity q).output))
  relation (s : S.signature.Rel) : MonoOver ((r.input ((S.signature.relInputs s).map i.onSort)).obj (r.carrier B))
  domain (f : S.signature.Partial) :
    MonoOver ((r.input ((S.signature.partialArity f).inputs.map i.onSort)).obj (r.carrier B))
  partialValue (f : S.signature.Partial) :
    (domain f).obj.left ⟶ r.view.obj (r.carrier B (i.onSort (S.signature.partialArity f).output))

end SHIGURE.SemanticChanges.CanonicalPrimitive
