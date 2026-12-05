import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedAssignments
import Formal.SHIGURE.Part1.ContextSelectedMorphisms

/-! # Position-preserving transport for maps on named reducts

Theorem 7.6 lifts endpoint maps back to the shared mixed signature.
These APIs commute tuple transport and output transport with arbitrary
ambient carrier maps agreeing on each original named carrier.
-/

universe u
namespace SHIGURE.SignatureNames
variable {S T : Signature.{u}} (n : SignatureNames S T) {A B : Structure T}

/-- Named-reduct API: every ambient tuple comes from a unique tuple at the original positions. -/
def namedArgumentsEquiv {Γ : List S.SortType} {Δ : List T.SortType}
    (shape : Γ.map n.onSort = Δ) :
    Assignment (n.restrict A).carrier Γ ≃ Assignment A.carrier Δ :=
  (SemanticChanges.LiteralMixed.assignmentEquiv n.onSort (fun _ => rfl) Γ).symm.trans
    (Equiv.cast (congrArg (Assignment A.carrier) shape))

/-- Named tuple API: the equivalence inserts all original coordinates and then transports the arity. -/
theorem namedArgumentsEquiv_apply {Γ : List S.SortType} {Δ : List T.SortType}
    (shape : Γ.map n.onSort = Δ) (xs : Assignment (n.restrict A).carrier Γ) :
    n.namedArgumentsEquiv (A := A) shape xs =
      (shape ▸ xs.mapSorts n.onSort) := by
  cases shape
  rfl

/-- Named tuple API: an ambient carrier map agreeing on every named sort commutes with the full tuple equivalence. -/
theorem map_namedArgumentsEquiv
    (m : ∀ s, A.carrier s → B.carrier s) (g : StructureMap (n.restrict A) (n.restrict B))
    (same : ∀ s x, m (n.onSort s) x = g.onSort s x)
    {Γ : List S.SortType} {Δ : List T.SortType} (shape : Γ.map n.onSort = Δ)
    (xs : Assignment (n.restrict A).carrier Γ) :
    (n.namedArgumentsEquiv (A := A) shape xs).map m =
      n.namedArgumentsEquiv (A := B) shape (xs.map g.onSort) := by
  cases shape
  apply Assignment.ext_mapSorts n.onSort
  intro s v
  simp only [namedArgumentsEquiv_apply, Assignment.map_apply, Assignment.mapSorts_apply]
  exact same s (xs v)

/-- Named output API: the same carrier agreement commutes with the actual operation-result sort transport. -/
theorem map_namedOutput
    (m : ∀ s, A.carrier s → B.carrier s) (g : StructureMap (n.restrict A) (n.restrict B))
    (same : ∀ s x, m (n.onSort s) x = g.onSort s x)
    {s : S.SortType} {t : T.SortType} (shape : n.onSort s = t)
    (x : (n.restrict A).carrier s) :
    m t (cast (congrArg A.carrier shape) x) =
      cast (congrArg B.carrier shape) (g.onSort s x) := by
  cases shape
  exact same s x

end SHIGURE.SignatureNames
