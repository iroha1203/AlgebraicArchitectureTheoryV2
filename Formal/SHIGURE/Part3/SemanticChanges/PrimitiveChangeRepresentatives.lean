import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveRepresentativeTotal

/-! # Independent primitive representatives of a changing-theory arrow

Theorem 7.6 identifies interpretation representatives by mutual derivability
and the induced cast of the original primitive carrier maps. The relation
does not retain the choice of a derivation tree as object data.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- An arbitrary interpretation together with independent primitive maps at
the two original endpoint models. -/
abbrev PrimitiveChangeRepresentative {S T : Theory.{u}} (A : Model S) (B : Model T) :=
  Σ i : Interpretation S T, PrimitiveModelMap i A B

namespace PrimitiveChangeRepresentative

variable {S T : Theory.{u}} {A : Model S} {B : Model T}

/-- The primitive relation uses actual mutual derivability and its original
carrier transport, rather than equality of semantic arrows. -/
def Related (X Y : PrimitiveChangeRepresentative A B) : Prop :=
  ∃ same : X.1.Equivalent Y.1, PrimitiveModelMap.transportInterpretation same X.2 = Y.2

/-- Every representative relates to itself with unchanged original maps. -/
theorem related_refl (X : PrimitiveChangeRepresentative A B) : Related X X :=
  ⟨Interpretation.Equivalent.refl X.1, PrimitiveModelMap.transportInterpretation_refl X.2⟩

/-- The reverse mutual derivation reverses the original carrier transport. -/
theorem related_symm {X Y : PrimitiveChangeRepresentative A B} (h : Related X Y) :
    Related Y X := by
  rcases h with ⟨same, h⟩
  refine ⟨same.symm, ?_⟩
  rw [← h, PrimitiveModelMap.transportInterpretation_symm]

/-- Successive representative changes compose the original carrier casts. -/
theorem related_trans {X Y Z : PrimitiveChangeRepresentative A B}
    (h : Related X Y) (k : Related Y Z) : Related X Z := by
  rcases h with ⟨first, h⟩
  rcases k with ⟨second, k⟩
  refine ⟨first.trans second, ?_⟩
  rw [← PrimitiveModelMap.transportInterpretation_trans first second X.2, h, k]

/-- The setoid is generated from primitive representative transport. -/
def setoid (A : Model S) (B : Model T) : Setoid (PrimitiveChangeRepresentative A B) where
  r := Related
  iseqv := ⟨related_refl, related_symm, related_trans⟩

/-- Read a representative as the actual original total arrow. -/
def toTotalHom (X : PrimitiveChangeRepresentative A B) :
    TotalModel.ofModel S A ⟶ TotalModel.ofModel T B := X.2.toTotalHom

/-- Each original primitive carrier value survives the total readout. -/
theorem toTotalHom_apply (X : PrimitiveChangeRepresentative A B)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    (TotalModel.state X.toTotalHom).hom.onSort s x = X.2.onSort s x := rfl

/-- A primitive-related pair has exactly the same whole actual total arrow. -/
theorem toTotalHom_eq_of_related {X Y : PrimitiveChangeRepresentative A B}
    (h : Related X Y) : X.toTotalHom = Y.toTotalHom := by
  rcases h with ⟨same, h⟩
  change X.2.toTotalHom = Y.2.toTotalHom
  rw [← h]
  exact (PrimitiveModelMap.transportInterpretation_toTotalHom same X.2).symm

end PrimitiveChangeRepresentative

/-- All primitive changes at independent fixed endpoints, identifying
mutually derivable interpretations and the transported original maps. -/
abbrev PrimitiveChangeQuotient {S T : Theory.{u}} (A : Model S) (B : Model T) :=
  Quotient (PrimitiveChangeRepresentative.setoid A B)

namespace PrimitiveChangeQuotient

variable {S T : Theory.{u}} {A : Model S} {B : Model T}

/-- Insert the independently supplied interpretation and original primitive maps. -/
def mk (i : Interpretation S T) (H : PrimitiveModelMap i A B) : PrimitiveChangeQuotient A B :=
  Quotient.mk _ ⟨i, H⟩

/-- The actual total arrow is independent of the primitive representative. -/
def toTotalHom (X : PrimitiveChangeQuotient A B) :
    TotalModel.ofModel S A ⟶ TotalModel.ofModel T B :=
  Quotient.lift PrimitiveChangeRepresentative.toTotalHom
    (fun _ _ h => PrimitiveChangeRepresentative.toTotalHom_eq_of_related h) X

/-- Inserting a representative reads exactly its whole original total arrow. -/
@[simp] theorem toTotalHom_mk (i : Interpretation S T) (H : PrimitiveModelMap i A B) :
    (mk i H).toTotalHom = H.toTotalHom := rfl

/-- All original primitive values survive the representative-independent readout. -/
theorem toTotalHom_mk_apply (i : Interpretation S T) (H : PrimitiveModelMap i A B)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    (TotalModel.state (mk i H).toTotalHom).hom.onSort s x = H.onSort s x := rfl

/-- Actual mutual derivability identifies the transported primitive input. -/
theorem mk_transport {i j : Interpretation S T} (same : i.Equivalent j)
    (H : PrimitiveModelMap i A B) :
    mk i H = mk j (PrimitiveModelMap.transportInterpretation same H) :=
  Quotient.sound ⟨same, rfl⟩

end PrimitiveChangeQuotient
end SHIGURE.SemanticChanges
