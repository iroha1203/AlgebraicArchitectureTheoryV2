import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveChangeQuotientEquality

/-! # Every actual total arrow from its primitive representative class

The inverse eliminates the actual quotient theory arrow. Each representative
uses the original model map to generate primitive preservation. Uniqueness,
proved from the primitive relation, makes this construction independent of
the representative and of its mutual-derivation proof.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.PrimitiveChangeQuotient

open CategoryTheory

variable {S T : Theory.{u}} {A : Model S} {B : Model T}

/-- The primitive relation makes the class above any actual total arrow unique. -/
private theorem preimage_subsingleton
    (f : TotalModel.ofModel S A ⟶ TotalModel.ofModel T B) :
    Subsingleton {q : PrimitiveChangeQuotient A B // q.toTotalHom = f} :=
  ⟨fun a b => Subtype.ext (toTotalHom_injective (a.property.trans b.property.symm))⟩

/-- Eliminate an arbitrary quotient base into its unique primitive preimage.
The state is the original input map, rather than a selected semantic arrow. -/
def recover (f : TotalModel.ofModel S A ⟶ TotalModel.ofModel T B) :
    {q : PrimitiveChangeQuotient A B // q.toTotalHom = f} := by
  letI := fun f => preimage_subsingleton (A := A) (B := B) f
  rcases f with ⟨base, state⟩
  exact Quotient.recOnSubsingleton
    (motive := fun base : S ⟶ T =>
      ∀ state : A ⟶ (Theory.modelPullback base).obj B,
        {q : PrimitiveChangeQuotient A B // q.toTotalHom = TotalModel.homMk base state})
    base
    (fun i state => ⟨mk i (PrimitiveModelMap.ofModelHom state), by
      change TotalModel.homMk (A := TotalModel.ofModel S A) (B := TotalModel.ofModel T B)
        (Theory.ofInterpretation i)
        (PrimitiveModelMap.ofModelHom state).toModelHom = _
      rw [PrimitiveModelMap.toModelHom_ofModelHom]
      rfl⟩)
    state

/-- Read any actual total arrow as its representative-independent original primitive class. -/
def ofTotalHom (f : TotalModel.ofModel S A ⟶ TotalModel.ofModel T B) :
    PrimitiveChangeQuotient A B := (recover f).val

/-- Every actual total arrow, with arbitrary quotient base, is recovered in full. -/
@[simp] theorem toTotalHom_ofTotalHom
    (f : TotalModel.ofModel S A ⟶ TotalModel.ofModel T B) :
    (ofTotalHom f).toTotalHom = f := (recover f).property

/-- The inverse also recovers every independently supplied entire primitive class. -/
@[simp] theorem ofTotalHom_toTotalHom (q : PrimitiveChangeQuotient A B) :
    ofTotalHom q.toTotalHom = q :=
  toTotalHom_injective (toTotalHom_ofTotalHom q.toTotalHom)

/-- All primitive representative classes present the full changing-theory Hom set. -/
def totalHomEquiv (A : Model S) (B : Model T) :
    PrimitiveChangeQuotient A B ≃ (TotalModel.ofModel S A ⟶ TotalModel.ofModel T B) where
  toFun := toTotalHom
  invFun := ofTotalHom
  left_inv := ofTotalHom_toTotalHom
  right_inv := toTotalHom_ofTotalHom

/-- The inverse returns the original input class for every explicit primitive representative. -/
theorem ofTotalHom_primitive {i : Interpretation S T} (H : PrimitiveModelMap i A B) :
    ofTotalHom H.toTotalHom = mk i H := ofTotalHom_toTotalHom (mk i H)

/-- Recovered primitive classes retain the whole original quotient theory arrow. -/
theorem ofTotalHom_theory (f : TotalModel.ofModel S A ⟶ TotalModel.ofModel T B) :
    TotalModel.theory (ofTotalHom f).toTotalHom = TotalModel.theory f :=
  congrArg TotalModel.theory (toTotalHom_ofTotalHom f)

/-- Recovery retains the original state at all original source sorts and elements,
including the carrier transport determined by whole total equality. -/
theorem ofTotalHom_state (f : TotalModel.ofModel S A ⟶ TotalModel.ofModel T B) :
    HEq (TotalModel.state (ofTotalHom f).toTotalHom) (TotalModel.state f) := by
  have dep : ∀ (g : TotalModel.ofModel S A ⟶ TotalModel.ofModel T B), g = f →
      HEq (TotalModel.state g) (TotalModel.state f) := by
    intro g same
    subst g
    rfl
  exact dep _ (toTotalHom_ofTotalHom f)

end SHIGURE.SemanticChanges.PrimitiveChangeQuotient
