import Formal.SHIGURE.Part6.PartialPresentations.TermAtoms
import Formal.SHIGURE.Part6.PartialPresentations.RecordedReadings

/-! # Strong Kleene semantics and soundness (Construction 18.5 and Theorem 18.6)

## Implementation notes

We keep the typed contexts and terms of Part 1. New formula constructors
allow arbitrary term arguments, negation and universal quantification.
In particular, negation is a formula operation, not a test for a missing
record. Classical evaluation quantifies over all elements of the fixed
carrier, with the same assignments used by three-valued evaluation.
-/

namespace SHIGURE.Observation

universe u

/-- The classical extension of the positive language for Construction 18.5. -/
inductive KFormula (σ : Signature.{u}) : List σ.SortType → Type u
  | atom {Γ} (a : TermAtom σ Γ) : KFormula σ Γ
  | truth {Γ} : KFormula σ Γ
  | falsehood {Γ} : KFormula σ Γ
  | neg {Γ} (p : KFormula σ Γ) : KFormula σ Γ
  | conj {Γ} (p q : KFormula σ Γ) : KFormula σ Γ
  | disj {Γ} (p q : KFormula σ Γ) : KFormula σ Γ
  | ex {Γ s} (p : KFormula σ (s :: Γ)) : KFormula σ Γ
  | univ {Γ s} (p : KFormula σ (s :: Γ)) : KFormula σ Γ

namespace KFormula

variable {σ : Signature.{u}} {F : Frame σ} {Γ : List σ.SortType}

/-- Ordinary classical semantics on a completed structure. -/
def Holds : {Γ : List σ.SortType} → KFormula σ Γ → World F → Assignment F.carrier Γ → Prop
  | _, .atom a, w, γ => a.Holds w γ
  | _, .truth, _, _ => True
  | _, .falsehood, _, _ => False
  | _, .neg p, w, γ => ¬ Holds p w γ
  | _, .conj p q, w, γ => Holds p w γ ∧ Holds q w γ
  | _, .disj p q, w, γ => Holds p w γ ∨ Holds q w γ
  | _, .ex p, w, γ => ∃ x, Holds p w (.cons x γ)
  | _, .univ p, w, γ => ∀ x, Holds p w (.cons x γ)

/-- Compositional strong Kleene evaluation without combining slot occurrences. -/
noncomputable def eval : {Γ : List σ.SortType} → KFormula σ Γ → Readings F →
    Assignment F.carrier Γ → Truth
  | _, .atom a, d, γ => a.eval d γ
  | _, .truth, _, _ => .yes
  | _, .falsehood, _, _ => .no
  | _, .neg p, d, γ => (eval p d γ).neg
  | _, .conj p q, d, γ => (eval p d γ).conj (eval q d γ)
  | _, .disj p q, d, γ => (eval p d γ).disj (eval q d γ)
  | _, .ex p, d, γ => Truth.any fun x => eval p d (.cons x γ)
  | _, .univ p, d, γ => Truth.all fun x => eval p d (.cons x γ)

/-- Formula induction at any one world realizing the atomic readings. -/
theorem allows (p : KFormula σ Γ) {d : Readings F} {w : World F} (h : d.Agrees w)
    (γ : Assignment F.carrier Γ) : (p.eval d γ).Allows (p.Holds w γ) := by
  induction p with
  | atom a => exact a.sound h γ
  | truth => exact True.intro
  | falsehood => exact id
  | neg _ ih => exact Truth.allows_neg (ih γ)
  | conj _ _ hp hq => exact Truth.allows_conj (hp γ) (hq γ)
  | disj _ _ hp hq => exact Truth.allows_disj (hp γ) (hq γ)
  | ex _ ih => exact Truth.allows_any (fun x => ih (.cons x γ))
  | univ _ ih => exact Truth.allows_all (fun x => ih (.cons x γ))

/-- Theorem 18.6 on any nonempty family respecting the primitive data. -/
theorem sound (p : KFormula σ Γ) {C : Set (World F)} (hc : C.Nonempty) {d : Readings F}
    (hd : ∀ w ∈ C, d.Agrees w) (γ : Assignment F.carrier Γ) (h : p.eval d γ ≠ .unknown) :
    value C (fun w => p.Holds w γ) = some (p.eval d γ) :=
  value_of_allows hc h (fun w hw => p.allows (hd w hw) γ)

/-- Theorem 18.6 for direct lookup in the records of Definition 18.1. -/
theorem sound_records (p : KFormula σ Γ) {P : Presentation F} (hc : P.Comp.Nonempty)
    (γ : Assignment F.carrier Γ) (h : p.eval P.readings γ ≠ .unknown) :
    value P.Comp (fun w => p.Holds w γ) = some (p.eval P.readings γ) :=
  p.sound hc (fun _ hw => P.agrees_readings hw) γ h

end KFormula
end SHIGURE.Observation
