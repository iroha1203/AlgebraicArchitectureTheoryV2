import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartISignature

/-! # The original comparison acts on every Part I term -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE

variable {V : VertexSignatures} {v : Fin V.vertexCount} {k R T : Type u}
variable [CommRing k] [CommRing R] [CommRing T] [Algebra R T]
variable {A B : SemanticData V.signature R}

/-- The comparison is the identity on the coefficient sort and the
original comparison on each vector carrier. -/
def partIComparisonCarrier (m : SemanticComparison A B) :
    (s : V.PartISort v) → V.partICarrier v T s → V.partICarrier v T s
  | none => id
  | some s => m.onCarrier s.down.val

private theorem primitive_comm (m : SemanticComparison A B) (p : V.PrimitiveAt v)
    (x : Assignment (V.partICarrier v T) (V.partIPrimitiveArity v p).inputs) :
    partIComparisonCarrier m (V.partIPrimitiveArity v p).output (partIPrimitiveValue A p x) =
      partIPrimitiveValue B p (x.map (partIComparisonCarrier m)) :=
  m.primitive p.val (fun z => x (finVar (V.partIPrimitiveInput v p) z.1) z.2)

/-- The comparison is the identity on a fixed coordinate carrier. -/
theorem partIComparison_fixedCarrier_apply (m : SemanticComparison A B) (s : Fin V.carrierCount)
    (h : V.signature.fixedSort s) (x : Fin (V.rank s) → T) :
    m.onCarrier (S := T) s x = x :=
  congrArg (fun f : (Fin (V.rank s) → T) ≃ₗ[T] (Fin (V.rank s) → T) => f x)
    (m.fixedSort (S := T) s h)

private theorem builtin_comm (c : k →+* R) (m : SemanticComparison A B) (b : V.PartIBuiltin v k)
    (x : Assignment (V.partICarrier v T) (V.partIBuiltinArity v b).inputs) :
    partIComparisonCarrier m (V.partIBuiltinArity v b).output (partIBuiltinValue c A b x) =
      partIBuiltinValue c B b (x.map (partIComparisonCarrier m)) := by
  cases b with
  | vectorZero s => exact map_zero (m.onCarrier s.val)
  | vectorAdd s => exact map_add (m.onCarrier s.val) _ _
  | vectorSmul s => exact map_smul (m.onCarrier s.val) _ _
  | scalarConstant a => rfl
  | scalarParameter a _ => exact congrArg (algebraMap R T) (congrFun m.parameter a)
  | scalarAdd => rfl
  | scalarMul => rfl
  | coordinate s hs j =>
    change x .here j = m.onCarrier s.val (x .here) j
    exact (congrFun (partIComparison_fixedCarrier_apply m s.val hs (x .here)) j).symm
  | vectorOfCoordinates s hs =>
    let coords (j : Fin (V.rank s.val)) : T :=
      x (finVar (fun _ : Fin (V.rank s.val) => (none : V.PartISort v)) j)
    change m.onCarrier (S := T) s.val coords = coords
    exact partIComparison_fixedCarrier_apply m s.val hs coords

/-- Every original comparison preserves the complete vertex signature.
The fixed chart comparison conditions supply both chart branches. -/
def partIChartComparison (c : k →+* R) (m : SemanticComparison A B) :
    StructureMap (partIStructure (v := v) (T := T) c A) (partIStructure (v := v) (T := T) c B) where
  onSort := partIComparisonCarrier m
  total_comm
    | .inl b, x => builtin_comm c m b x
    | .inr p, x => primitive_comm m p.val x
  relation_mem r := r.elim
  partial_mem r := r.elim
  partial_comm r := r.elim
  quantity_comm q x := primitive_comm m q.down.val x

/-- Comparison carries the value of every original Part I term, including strict bindings. -/
theorem partIComparison_value_comm (c : k →+* R) (m : SemanticComparison A B)
    {Γ s} (t : SHIGURE.Term (V.partISignature v k) Γ s) (x : Assignment (V.partICarrier v T) Γ) :
    partIComparisonCarrier m s (t.totalValue (partIStructure c A) x) =
      t.totalValue (partIStructure c B) (x.map (partIComparisonCarrier m)) :=
  t.evaluates_unique (partIStructure c B) _
    ((partIChartComparison (v := v) (T := T) c m).evaluates_map t _ _
      (t.evaluates_totalValue (partIStructure c A) x))
    (t.evaluates_totalValue (partIStructure c B) _)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
