import Formal.SHIGURE.Part6.RepairObservation.Selected.Primitive

/-! # One equation and the identity repair

## Implementation notes

Proposition 21.16 uses a single Chapter 1 law. The left term is the
composition of the two unknown operations, while the right term is the
fixed zero operation. Constraining changes to the identity gives a
solution family with a singleton or empty fiber, whose nonemptiness
is the actual question posed to the decision procedure.
-/

namespace SHIGURE.Query.Selected

/-- The term for the unknown selector σ on the point variable. -/
def selectorTerm (m : ℕ) : Term (signature m) [.point] .index :=
  Term.app (sig := signature m) (.total (Symbol.sigma (m := m)))
    (Term.argsCons (.var .here : Term (signature m) [.point] .point) Term.argsNil)

/-- The left-hand side βσ in Proposition 21.16. -/
def selectedTerm (m : ℕ) : Term (signature m) [.point] .bit :=
  Term.app (sig := signature m) (.total (Symbol.beta (m := m)))
    (Term.argsCons (selectorTerm m) Term.argsNil)

/-- The right-hand side, the zero operation on the same singleton. -/
def zeroTerm (m : ℕ) : Term (signature m) [.point] .bit :=
  Term.app (sig := signature m) (.total (Symbol.zero (m := m)))
    (Term.argsCons (.var .here : Term (signature m) [.point] .point) Term.argsNil)

/-- Proposition 21.16. Impose exactly one equality with a one-point context. -/
def equation (m : ℕ) : Law (signature m) :=
  Law.equality (selectedTerm m) (zeroTerm m)

/-- The declaration family contains a single law name. -/
def theory (m : ℕ) : Theory.{0} where
  signature := signature m
  LawName := Unit
  law _ := equation m

variable {m : ℕ}

/-- Proposition 21.16. The semantic value of βσ is exactly the bit at
the unknown position. -/
theorem selectedTerm_value (x : Input m)
    (u : Assignment (realize x).carrier [.point]) :
    (selectedTerm m).totalValue (realize x) u = x.2 x.1 := rfl

/-- The Law evaluation of Definition 1.5 is the required zero test. -/
theorem equation_iff (x : Input m) : (equation m).Holds (realize x) ↔ x.2 x.1 = 0 := by
  rw [equation, Law.holds_equality_totalValue_iff]
  exact ⟨fun h => h (Assignment.cons () Assignment.empty), fun h _ => h⟩

/-- All the primitive laws hold exactly at inputs with zero selected bit. -/
theorem theory_iff (x : Input m) : (theory m).Holds (realize x) ↔ x.2 x.1 = 0 :=
  ⟨fun h => (equation_iff x).mp (h ()), fun h _ => (equation_iff x).mpr h⟩

/-- The solution family of Proposition 21.16, with only identity change allowed. -/
def Repairs (x : Input m) :=
  {f : Input m → Input m // f = id ∧ (theory m).Holds (realize (f x))}

/-- Proposition 21.16. Distinct successful repairs cannot occur. -/
instance subsingletonRepairs (x : Input m) : Subsingleton (Repairs x) :=
  ⟨fun f g => Subtype.ext (f.property.1.trans g.property.1.symm)⟩

/-- The identity is a repair precisely at a zero selected bit. -/
theorem repairs_iff (x : Input m) : Nonempty (Repairs x) ↔ x.2 x.1 = 0 := by
  constructor
  · rintro ⟨⟨f, rfl, h⟩⟩
    exact (theory_iff x).mp h
  · exact fun h => ⟨⟨id, rfl, (theory_iff x).mpr h⟩⟩

/-- A nonzero selected bit leaves the entire repair fiber empty. -/
theorem empty_repairs_iff (x : Input m) : IsEmpty (Repairs x) ↔ x.2 x.1 ≠ 0 := by
  rw [← not_nonempty_iff, repairs_iff]

end SHIGURE.Query.Selected
