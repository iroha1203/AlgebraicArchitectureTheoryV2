import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorMaps
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphExpressions

/-! # Evaluation of typed expressions on section tables (Theorem 22.2a)

## Implementation notes

Use the written PolynomialTerm of Definition 6.1 and TensorExpression of
Chapter 4. Polynomial variables may be repeated, while typed tensor maps
act on sums of pure tensors. The section evaluator reads the scalar and
additive graphs of the requested open, and every primitive operation leaf
from the same table. Commutation with changes of open uses the actual
coefficient map of the scheme.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.TensorTables

open AlgebraicGeometry CategoryTheory Opposite RealizationFamilies TensorRealization
open FunctionGraph ModuleGraphs

variable {X : Scheme.{u}} {σ : Signature.{u}} {k : Type u} [CommRing k]
    {ss : List σ.SortType} {s : σ.SortType} {A B : TensorTables X σ}

/-- Evaluate the given polynomial term by taking the unique outputs of
the existing primitive tables, including zero and scalar queries. -/
def evalTable (A : TensorTables X σ) (U : X.Opens) (c : k →+* Γ(X, U))
    (x : ∀ i : TensorPosition ss, (A.carrier i.1).carrier U) :
    ∀ {s}, PolynomialTerm k σ ss s → (A.carrier s).carrier U
  | _, .var i => x ⟨_, i⟩
  | _, .total f t => value ((A.total f).val U).val (fun i => A.evalTable U c x (t i))
  | _, .quantity q t => value ((A.quantity q).val U).val (fun i => A.evalTable U c x (t i))
  | s, .zero _ => Data.zero ((A.carrier s).ops U)
  | s, .add t w => Data.add ((A.carrier s).ops U) (A.evalTable U c x t) (A.evalTable U c x w)
  | s, .smul a t => Data.smul ((A.carrier s).ops U) (c a) (A.evalTable U c x t)

/-- Every primitive and composed term has its value in the section
structure attached to the reconstructed sheaf operations. -/
theorem evalTable_eq (A : TensorTables X σ) (U : X.Opens) (c : k →+* Γ(X, U))
    (x : ∀ i : TensorPosition ss, (A.carrier i.1).carrier U) (t : PolynomialTerm k σ ss s) :
    A.evalTable U c x t = t.eval c (sectionsStructure A.structureData U) x := by
  induction t with
  | var i => rfl
  | total f args ih =>
    exact (congrArg (value ((A.total f).val U).val) (funext ih)).trans
      (assembleOperation_pure A.quasi (A.total f) U _).symm
  | quantity q args ih =>
    exact (congrArg (value ((A.quantity q).val U).val) (funext ih)).trans
      (assembleOperation_pure A.quasi (A.quantity q) U _).symm
  | zero s => rfl
  | add t w ht hw => exact congrArg₂ (Data.add _) ht hw
  | smul a t ht => exact congrArg (Data.smul _ (c a)) ht

/-- The primitive output of an arbitrary structure map on a term is
obtained by applying the input graphs before evaluation. -/
theorem evalTable_map (m : A ⟶ B) (U : X.Opens) (c : k →+* Γ(X, U))
    (x : ∀ i : TensorPosition ss, (A.carrier i.1).carrier U) (t : PolynomialTerm k σ ss s) :
    value ((m.onSort s).val U) (A.evalTable U c x t) =
      B.evalTable U c (fun i => value ((m.onSort i.1).val U) (x i)) t := by
  rw [evalTable_eq, evalTable_eq]
  exact PolynomialTerm.eval_map c (sectionsStructureMap (structureMap m) U) x t

/-- Evaluating a polynomial with the coefficient sections of the given
test scheme commutes with restriction to any smaller open. -/
theorem evalTable_restrict (A : TensorTables X σ) (b : X ⟶ Spec (CommRingCat.of k))
    {U V : X.Opens} (h : V ≤ U)
    (x : ∀ i : TensorPosition ss, (A.carrier i.1).carrier U) (t : PolynomialTerm k σ ss s) :
    value ((A.carrier s).res (homOfLE h)) (A.evalTable U (sectionBaseMap b U) x t) =
      A.evalTable V (sectionBaseMap b V)
        (fun i => value ((A.carrier i.1).res (homOfLE h)) (x i)) t := by
  rw [evalTable_eq, evalTable_eq]
  exact PolynomialTerm.eval_sections_restrict b A.structureData h x t

/-- Two restrictions of evaluated terms are the single restriction of
all primitive inputs along the composite inclusion. -/
theorem evalTable_restrict_comp (A : TensorTables X σ) (b : X ⟶ Spec (CommRingCat.of k))
    {U V W : X.Opens} (h : V ≤ U) (i : W ≤ V)
    (x : ∀ i : TensorPosition ss, (A.carrier i.1).carrier U) (t : PolynomialTerm k σ ss s) :
    value ((A.carrier s).res (homOfLE i)) (value ((A.carrier s).res (homOfLE h))
      (A.evalTable U (sectionBaseMap b U) x t)) =
    A.evalTable W (sectionBaseMap b W)
      (fun j => value ((A.carrier j.1).res (homOfLE (i.trans h))) (x j)) t :=
  ((A.carrier s).compose (homOfLE i) (homOfLE h) _).symm.trans
    (A.evalTable_restrict b (i.trans h) x t)

variable {p q : TensorShape σ.SortType}

/-- A written tensor expression is unchanged by transport of its carrier
structure along the established object equality. -/
private theorem tensor_transport {R : Type u} [CommRing R] {M N : TensorStructure R σ}
    (e : TensorExpression R σ p q) (h : M = N) :
    Eq.mp (congrArg (fun E => p.module E →ₗ[R] q.module E) h) (e.eval M) = e.eval N := by
  subst N
  rfl

/-- The full linear tensor expression, including all structural tensor
maps, agrees over the ring of every open with its section interpretation. -/
theorem tensor_eval (A : TensorTables X σ) (U : X.Opens)
    (e : TensorExpression Γ(X, U) σ p q) :
    Eq.mp (congrArg (fun E => p.module E →ₗ[Γ(X, U)] q.module E) (A.onOpen_assemble U))
        ((A.onOpen U).evaluate e) = e.eval (sectionsStructure A.structureData U) := by
  rw [TensorGraphs.Object.evaluate_eq]
  exact tensor_transport e (A.onOpen_assemble U)

/-- All structure-preserving comparisons commute with the table
evaluation of any written tensor expression. -/
theorem tensor_eval_map (m : A ⟶ B) (U : X.Opens)
    (e : TensorExpression Γ(X, U) σ p q) :
    let l := TensorGraphs.Object.assembleMap ((evaluate U).map m)
    (q.mapSorts l.onSort).comp ((A.onOpen U).evaluate e) =
      ((B.onOpen U).evaluate e).comp (p.mapSorts l.onSort) := by
  intro l
  rw [TensorGraphs.Object.evaluate_eq, TensorGraphs.Object.evaluate_eq]
  exact TensorExpression.eval_natural l e

end SHIGURE.Reconstruction.ModuleSheaf.TensorTables
