import Formal.SHIGURE.Part3.SemanticChanges.NamedMapAssignmentTransport

/-! # Primitive preservation from original named endpoint maps

Theorem 7.6 uses actual maps of named reducts to preserve every named
ambient relation, partial domain and operation graph. Original tuple
positions are retained even when sort maps are not injective.
-/

universe u
namespace SHIGURE.SignatureNames
variable {S T : Signature.{u}} (n : SignatureNames S T) {A B : Structure T}

/-- Named relation API: the original reduct arrow preserves every ambient tuple of a named relation. -/
theorem named_relation_map
    (m : ∀ s, A.carrier s → B.carrier s) (g : StructureMap (n.restrict A) (n.restrict B))
    (same : ∀ s x, m (n.onSort s) x = g.onSort s x)
    (r : S.Rel) (xs : Assignment A.carrier (T.relInputs (n.onRel r)))
    (held : xs ∈ A.relation (n.onRel r)) : xs.map m ∈ B.relation (n.onRel r) := by
  obtain ⟨ys, rfl⟩ := (n.namedArgumentsEquiv (A := A) (n.relInputs r)).surjective xs
  rw [n.map_namedArgumentsEquiv m g same]
  simp only [namedArgumentsEquiv_apply] at held ⊢
  exact (n.restrict_relation_mem_iff B r _).1
    (g.relation_mem r ys ((n.restrict_relation_mem_iff A r ys).2 held))

/-- Named domain API: domain membership is preserved forward on all original tuples, without reflection. -/
theorem named_domain_map
    (m : ∀ s, A.carrier s → B.carrier s) (g : StructureMap (n.restrict A) (n.restrict B))
    (same : ∀ s x, m (n.onSort s) x = g.onSort s x)
    (p : S.Partial) (xs : Assignment A.carrier (T.partialArity (n.onPartial p)).inputs)
    (held : xs ∈ A.partialDomain (n.onPartial p)) : xs.map m ∈ B.partialDomain (n.onPartial p) := by
  obtain ⟨ys, rfl⟩ := (n.namedArgumentsEquiv (A := A) (congrArg Arity.inputs (n.partialArity p))).surjective xs
  rw [n.map_namedArgumentsEquiv m g same]
  simp only [namedArgumentsEquiv_apply] at held ⊢
  exact (n.restrict_partialDomain_mem_iff B p _).1
    (g.partial_mem p ys ((n.restrict_partialDomain_mem_iff A p ys).2 held))

/-- Named graph API: every total, partial-value and quantity graph is preserved by its original reduct arrow. -/
theorem named_graph_map
    (m : ∀ s, A.carrier s → B.carrier s) (g : StructureMap (n.restrict A) (n.restrict B))
    (same : ∀ s x, m (n.onSort s) x = g.onSort s x)
    (op : Operation S) (xs : Assignment A.carrier (n.operation op).arity.inputs)
    (y : A.carrier (n.operation op).arity.output)
    (held : A.Graph (n.operation op) xs y) :
    B.Graph (n.operation op) (xs.map m) (m _ y) := by
  obtain ⟨ys, rfl⟩ := (n.namedArgumentsEquiv (A := A)
    (congrArg Arity.inputs (n.operationArity op))).surjective xs
  obtain ⟨z, rfl⟩ := (Equiv.cast
    (congrArg A.carrier (congrArg Arity.output (n.operationArity op)))).surjective y
  simp only [Equiv.cast_apply] at held ⊢
  rw [n.map_namedArgumentsEquiv m g same, n.map_namedOutput m g same (congrArg Arity.output (n.operationArity op))]
  simp only [namedArgumentsEquiv_apply] at held ⊢
  exact (n.restrict_graph_iff B op _ _).1
    (g.map_graph op ys z ((n.restrict_graph_iff A op ys z).2 held))

end SHIGURE.SignatureNames
