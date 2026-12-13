import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticOfTerm
import Formal.SHIGURE.Part1.Reading

/-! # Arithmetic terms and actual interpretation pullback

Use the very operation terms of the given interpretation. Their translated
input lists can identify sorts but never identify argument positions.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open RealizationFamilies

variable {k : Type u} {S T : Theory.{u}} [IsEmpty T.signature.Partial]
  (i : Interpretation S T) {Γ : List S.signature.SortType} {s : S.signature.SortType}

/-- Substitute the translated arguments into each original defining term of the interpretation. -/
def translateArithmetic :
    ∀ {s}, PolynomialTerm k S.signature Γ s →
      PolynomialTerm k T.signature (Γ.map i.onSort) (i.onSort s)
  | _, .var v => .var (v.mapSorts i.onSort)
  | _, .total f a => substituteArithmetic
      (Var.reindex i.onSort (Γ := (S.signature.totalArity f).inputs)
        (fun v => translateArithmetic (a ⟨_, v⟩)))
      (ofTotalTerm k (i.translation.operation (.total f)))
  | _, .quantity q a => substituteArithmetic
      (Var.reindex i.onSort (Γ := (S.signature.quantityArity q).inputs)
        (fun v => translateArithmetic (a ⟨_, v⟩)))
      (ofTotalTerm k (i.translation.operation (.quantity q)))
  | _, .zero t => .zero (i.onSort t)
  | _, .add a b => .add (translateArithmetic a) (translateArithmetic b)
  | _, .smul r a => .smul r (translateArithmetic a)

variable {B : Structure T.signature} (h : T.Holds B) (M : CarrierArithmetic k B)

/-- The reindexed carriers use exactly the old arithmetic on the corresponding sorts. -/
def pullbackArithmetic : CarrierArithmetic k (i.pullbackStructure B h) where
  zero s := M.zero (i.onSort s)
  add s := M.add (i.onSort s)
  scale s := M.scale (i.onSort s)

/-- The original interpretation evaluates a translated primitive by its total value. -/
private theorem total_eq_defined (p : Term T.signature (Γ.map i.onSort) (i.onSort s))
    (x : Assignment B.carrier (Γ.map i.onSort)) (hd : p.defined.Holds B x) :
    p.totalValue B x = Interpretation.definedValue B p x hd :=
  p.evaluates_unique B x (Term.evaluates_totalValue B p x)
    (Interpretation.evaluates_definedValue B p x hd)

/-- Substitution on the actual interpretation commutes with all six Chapter 6 operations. -/
theorem value_translateArithmetic (x : Assignment (fun t => B.carrier (i.onSort t)) Γ)
    (p : PolynomialTerm k S.signature Γ s) :
    M.value (x.mapSorts i.onSort) (translateArithmetic i p) =
      (pullbackArithmetic i h M).value x p := by
  induction p with
  | var v => exact Assignment.mapSorts_apply i.onSort x v
  | zero t => rfl
  | add a b ia ib =>
    rw [translateArithmetic, CarrierArithmetic.value, ia, ib]
    rfl
  | smul r a ia =>
    rw [translateArithmetic, CarrierArithmetic.value, ia]
    rfl
  | total f a ih =>
    rw [translateArithmetic, CarrierArithmetic.value_substitute, CarrierArithmetic.value_ofTotalTerm,
      CarrierArithmetic.value]
    refine Eq.trans ?_ (total_eq_defined i (i.translation.operation (.total f)) _
      ((i.total f).sound B h _ True.intro))
    apply congrArg (Term.totalValue _ B)
    apply Assignment.ext_mapSorts i.onSort
    intro t v
    simp only [Var.reindex_mapSorts, Assignment.mapSorts_apply]
    exact ih ⟨t, v⟩
  | quantity q a ih =>
    rw [translateArithmetic, CarrierArithmetic.value_substitute, CarrierArithmetic.value_ofTotalTerm,
      CarrierArithmetic.value]
    refine Eq.trans ?_ (total_eq_defined i (i.translation.operation (.quantity q)) _
      ((i.quantity q).sound B h _ True.intro))
    apply congrArg (Term.totalValue _ B)
    apply Assignment.ext_mapSorts i.onSort
    intro t v
    simp only [Var.reindex_mapSorts, Assignment.mapSorts_apply]
    exact ih ⟨t, v⟩

/-- Translate both sides without adding any extra names to the interpreted signature. -/
def translateArithmeticLaw (L : PolynomialLaw k S.signature Γ s) :
    PolynomialLaw k T.signature (Γ.map i.onSort) (i.onSort s) :=
  ⟨translateArithmetic i L.left, translateArithmetic i L.right⟩

/-- The left side is the substitution of the original defining terms. -/
theorem translateArithmeticLaw_left (L : PolynomialLaw k S.signature Γ s) :
    (translateArithmeticLaw i L).left = translateArithmetic i L.left := rfl

/-- Proposition 7.9(4) translation rule. Project the translated equation to compare its right side
with evaluation of the representative's operation terms. -/
theorem translateArithmeticLaw_right (L : PolynomialLaw k S.signature Γ s) :
    (translateArithmeticLaw i L).right = translateArithmetic i L.right := rfl

/-- The translated Law and the Law on the actual pullback quantify over the same inputs. -/
theorem satisfies_translateArithmeticLaw_iff (L : PolynomialLaw k S.signature Γ s) :
    M.Satisfies (translateArithmeticLaw i L) ↔ (pullbackArithmetic i h M).Satisfies L := by
  have values (x : Assignment (fun t => B.carrier (i.onSort t)) Γ) :
      M.value (x.mapSorts i.onSort) (translateArithmeticLaw i L).left =
        M.value (x.mapSorts i.onSort) (translateArithmeticLaw i L).right ↔
      (pullbackArithmetic i h M).value x L.left = (pullbackArithmetic i h M).value x L.right := by
    simp only [translateArithmeticLaw_left, translateArithmeticLaw_right,
      value_translateArithmetic i h M]
  constructor
  · exact fun t x => (values x).mp (t _)
  · intro t y
    let x : Assignment (fun u => B.carrier (i.onSort u)) Γ := ⟨fun v => y (v.mapSorts i.onSort)⟩
    have e : x.mapSorts i.onSort = y := by
      apply Assignment.ext_mapSorts i.onSort
      intro u v
      exact Assignment.mapSorts_apply i.onSort x v
    rw [← e]
    exact (values x).mpr (t x)

end SHIGURE.PolynomialRealizations
