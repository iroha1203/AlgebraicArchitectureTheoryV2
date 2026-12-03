import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartITerms
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexEvaluation

/-! # The original vector Law syntax agrees with its Part I interpretation -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

variable {V : VertexSignatures} {v : Fin V.vertexCount} {k R T : Type u}
variable [CommRing k] [CommRing R] [CommRing T] [Algebra R T]
variable {q : ℕ} {Γ : Fin q → V.SortAt v}
variable (c : k →+* R) (A : SemanticData V.signature R)
variable (x : ∀ i, Fin (V.rank (Γ i).val) → T)

/-- The legacy vector term and the shared polynomial syntax evaluate the same
original expression, with only the already existing carrier numbering changed. -/
theorem Term.eval_lower_eq_toTarget :
    ∀ {s} (t : V.Term v k Γ s) (j : Fin (V.signature.typedShape.rank (V.signature.originalSort s.val))),
      A.evalTyped c (fun i z => x i (Fin.cast (V.signature.typedRank_original (Γ i).val) z)) t.lower j =
        t.toTarget.value c A x (Fin.cast (V.signature.typedRank_original s.val) j)
  | _, .var _, _ => rfl
  | _, .primitive p args, j => by
    change (A.primitive p.val _).run
      (fun z => A.evalTyped c _ (args z.1).lower ((V.signature.typedInputEquiv p.val) z).2) =
      (A.primitive p.val _).run (fun z => (args z.1).toTarget.value c A x z.2)
    refine congrArg (A.primitive p.val _).run (funext fun z => ?_)
    let i := ((V.signature.typedInputEquiv p.val) z).2
    have hi : Fin.cast (V.signature.typedRank_original (V.input p.val z.1)) i = z.2 :=
      Fin.ext rfl
    exact ((args z.1).eval_lower_eq_toTarget i).trans
      (congrArg ((args z.1).toTarget.value c A x) hi)
  | _, .zero _, _ => rfl
  | _, .add a b, j =>
    congrArg₂ (· + ·) (a.eval_lower_eq_toTarget j) (b.eval_lower_eq_toTarget j)
  | _, .smul a t, j =>
    congrArg (algebraMap R T (c a) * ·) (t.eval_lower_eq_toTarget j)

/-- The older vector Law is an equation in the very same local language. -/
def VectorLaw.toLocal {k : Type u} (e : VectorLaw V k) : LocalVectorLaw V k :=
  ⟨e.vertex, e.inputCount, e.input, e.output, e.lhs.toTarget, e.rhs.toTarget⟩

/-- Each original vector Law read from the existing presentation holds in
the local language of the same vertex on all coefficient algebras. -/
theorem VectorLaw.toLocal_holds_iff (e : VectorLaw V k) :
    e.toLocal.Holds c A ↔ EquationHolds c A e.equation := by
  constructor
  · intro h S _ _ y
    let x i j := y i (Fin.cast (V.signature.typedRank_original (e.input i).val).symm j)
    have restore i (j : Fin (V.signature.typedShape.rank (V.signature.originalSort (e.input i).val))) :
        x i (Fin.cast (V.signature.typedRank_original (e.input i).val) j) = y i j := by
      simp [x]
    funext j
    change A.evalTyped c y e.lhs.lower j = A.evalTyped c y e.rhs.lower j
    have a := e.lhs.eval_lower_eq_toTarget c A x j
    have b := e.rhs.eval_lower_eq_toTarget c A x j
    rw [show (fun i z => x i (Fin.cast (V.signature.typedRank_original (e.input i).val) z)) = y
      from funext (fun i => funext (restore i))] at a b
    exact a.trans ((congrFun (h S x) _).trans b.symm)
  · intro h S _ _ x
    funext j
    let y i z := x i (Fin.cast (V.signature.typedRank_original (e.input i).val) z)
    let j' := Fin.cast (V.signature.typedRank_original e.output.val).symm j
    have a := e.lhs.eval_lower_eq_toTarget c A x j'
    have b := e.rhs.eval_lower_eq_toTarget c A x j'
    have hj := congrFun (h S y) j'
    simpa only [j', Fin.cast_cast, Fin.cast_eq_self] using a.symm.trans (hj.trans b)
end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
