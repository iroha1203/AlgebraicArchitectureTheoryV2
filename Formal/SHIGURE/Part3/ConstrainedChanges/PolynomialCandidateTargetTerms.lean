import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexIncidence

/-! # Vertex-local polynomial terms for Laws and translations

Implementation notes. Definition 8.5 uses the same original primitive
applications in a vertex Law and in a generator translation targeting that
vertex. The mutual syntax lets fixed scalar expressions form shared vectors
and act on vectors of any local sort. Explicit coordinates are taken from
fixed charts, whether marked directly or shared across vertices. Changing a
moving basis uses its linear action on the vector as a whole. Ring operations and scalar action are part of the
polynomial language and do not require extra primitive symbols.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
variable (V : VertexSignatures) (v : Fin V.vertexCount) (k : Type u) {q : ℕ} (Γ : Fin q → V.SortAt v)

mutual
/-- Vector terms of one vertex in the typed polynomial language of Definition 8.5. -/
inductive TargetTerm : V.SortAt v → Type u
  | var (i : Fin q) : TargetTerm (Γ i)
  | primitive (p : V.PrimitiveAt v)
      (args : ∀ i, TargetTerm ⟨V.input p.val i, V.inputAt v p.val p.property i⟩) :
      TargetTerm ⟨V.output p.val, V.outputAt v p.val p.property⟩
  | zero (s : V.SortAt v) : TargetTerm s
  | add {s} (a b : TargetTerm s) : TargetTerm s
  | smul {s} (a : k) (t : TargetTerm s) : TargetTerm s
  | smulScalar {s} (a : TargetScalar) (t : TargetTerm s) : TargetTerm s
  | fixed (s : V.SortAt v) (hs : (V.sortOwner s.val).Shared)
      (coordinates : Fin (V.rank s.val) → TargetScalar) : TargetTerm s
  /-- Assemble a vector in any chart fixed by every comparison of Definition 8.5. -/
  | fixedAt (s : V.SortAt v) (hs : V.signature.fixedSort s.val)
      (coordinates : Fin (V.rank s.val) → TargetScalar) : TargetTerm s

/-- Ring expressions in retained parameters and shared fixed values in Definition 8.5. -/
inductive TargetScalar : Type u
  | scalar (a : k) : TargetScalar
  | parameter (i : Fin V.parameterCount) (declared : V.parameterAt v i) : TargetScalar
  | coordinate (s : V.SortAt v) (hs : (V.sortOwner s.val).Shared)
      (t : TargetTerm s) (j : Fin (V.rank s.val)) : TargetScalar
  /-- Read a coordinate from any chart fixed by every comparison of Definition 8.5. -/
  | coordinateAt (s : V.SortAt v) (hs : V.signature.fixedSort s.val)
      (t : TargetTerm s) (j : Fin (V.rank s.val)) : TargetScalar
  | add (a b : TargetScalar) : TargetScalar
  | mul (a b : TargetScalar) : TargetScalar
end

variable {V v k Γ} {R : Type u} [CommRing k] [CommRing R]

/-- The existing vertex language embeds by its original operations. -/
def Term.toTarget : ∀ {s}, V.Term v k Γ s → V.TargetTerm v k Γ s
  | _, .var i => .var i
  | _, .primitive p args => .primitive p (fun i => (args i).toTarget)
  | _, .zero s => .zero s
  | _, .add a b => .add a.toTarget b.toTarget
  | _, .smul a t => .smul a t.toTarget

mutual
/-- Substitute coordinate terms for all input coordinates of the target term. -/
def TargetTerm.build {n : ℕ} (x : ∀ i, Fin (V.rank (Γ i).val) → V.signature.CoordinateTerm k n) :
    ∀ {s}, V.TargetTerm v k Γ s → Fin (V.rank s.val) → V.signature.CoordinateTerm k n
  | _, .var i, j => x i j
  | _, .primitive p args, j => .primitive p.val (fun i => (args i.1).build x i.2) j
  | _, .zero _, _ => .scalar 0
  | _, .add a b, j => .add (a.build x j) (b.build x j)
  | _, .smul a t, j => .mul (.scalar a) (t.build x j)
  | _, .smulScalar a t, j => .mul (a.build x) (t.build x j)
  | _, .fixed _ _ f, j => (f j).build x
  | _, .fixedAt _ _ f, j => (f j).build x

/-- Generate fixed scalar ring operations as syntax without changing the list of primitive symbols. -/
def TargetScalar.build {n : ℕ} (x : ∀ i, Fin (V.rank (Γ i).val) → V.signature.CoordinateTerm k n) :
    V.TargetScalar v k Γ → V.signature.CoordinateTerm k n
  | .scalar a => .scalar a
  | .parameter i _ => .parameter i
  | .coordinate _ _ t j => t.build x j
  | .coordinateAt _ _ t j => t.build x j
  | .add a b => .add (a.build x) (b.build x)
  | .mul a b => .mul (a.build x) (b.build x)
end

variable (c : k →+* R) (A : SemanticData V.signature R) {T : Type u} [CommRing T] [Algebra R T]

mutual
/-- Independent interpretation of local target terms on each coefficient algebra. -/
def TargetTerm.value (x : ∀ i, Fin (V.rank (Γ i).val) → T) :
    ∀ {s}, V.TargetTerm v k Γ s → Fin (V.rank s.val) → T
  | _, .var i => x i
  | _, .primitive p args => fun j => (A.primitive p.val j).run (fun z => (args z.1).value x z.2)
  | _, .zero _ => 0
  | _, .add a b => a.value x + b.value x
  | _, .smul a t => (algebraMap R T (c a)) • t.value x
  | _, .smulScalar a t => a.value x • t.value x
  | _, .fixed _ _ f => fun j => (f j).value x
  | _, .fixedAt _ _ f => fun j => (f j).value x

/-- Independent fixed-scalar evaluation on the given target primitive operations and parameters. -/
def TargetScalar.value (x : ∀ i, Fin (V.rank (Γ i).val) → T) : V.TargetScalar v k Γ → T
  | .scalar a => algebraMap R T (c a)
  | .parameter i _ => algebraMap R T (A.parameter i)
  | .coordinate _ _ t j => t.value x j
  | .coordinateAt _ _ t j => t.value x j
  | .add a b => a.value x + b.value x
  | .mul a b => a.value x * b.value x
end

variable {n : ℕ} (z : Fin n → T) (x : ∀ i, Fin (V.rank (Γ i).val) → V.signature.CoordinateTerm k n)

mutual
/-- Compilation of each vector coordinate agrees with all-algebra evaluation in Definition 8.5. -/
theorem TargetTerm.build_value : ∀ {s} (t : V.TargetTerm v k Γ s) (j : Fin (V.rank s.val)),
    A.eval c z (t.build x j) = t.value c A (fun i j => A.eval c z (x i j)) j
  | _, .var _, _ => rfl
  | _, .primitive p args, j => by
    change (A.primitive p.val j).run _ = (A.primitive p.val j).run _
    exact congrArg (A.primitive p.val j).run (funext fun i => (args i.1).build_value i.2)
  | _, .zero _, _ => by simp [TargetTerm.build, SemanticData.eval, TargetTerm.value]
  | _, .add a b, j => congrArg₂ (· + ·) (a.build_value j) (b.build_value j)
  | _, .smul a t, j => congrArg (algebraMap R T (c a) * ·) (t.build_value j)
  | _, .smulScalar a t, j => congrArg₂ (· * ·) a.build_value (t.build_value j)
  | _, .fixed _ _ f, j => (f j).build_value
  | _, .fixedAt _ _ f, j => (f j).build_value

/-- Compilation of a fixed scalar expression agrees with its evaluation in Definition 8.5. -/
theorem TargetScalar.build_value : ∀ t : V.TargetScalar v k Γ,
    A.eval c z (t.build x) = t.value c A (fun i j => A.eval c z (x i j))
  | .scalar _ => rfl
  | .parameter _ _ => rfl
  | .coordinate _ _ t j => t.build_value j
  | .coordinateAt _ _ t j => t.build_value j
  | .add a b => congrArg₂ (· + ·) a.build_value b.build_value
  | .mul a b => congrArg₂ (· * ·) a.build_value b.build_value
end

variable {A} {B : SemanticData V.signature R} (g : SemanticComparison A B)
variable (y : ∀ i, Fin (V.rank (Γ i).val) → T)

mutual
/-- All ambient comparisons carry each local vector value, using linearity for scalar action. -/
theorem TargetTerm.value_comm : ∀ {s} (t : V.TargetTerm v k Γ s),
    g.onCarrier s.val (t.value c A y) =
      t.value c B (fun i => g.onCarrier (Γ i).val (y i))
  | _, .var _ => rfl
  | _, .primitive p args => by
    change (g.onCarrier (V.signature.output p.val))
      (fun j => (A.primitive p.val j).run
        (fun i => (args i.1).value c A y i.2)) = _
    refine (g.primitive (S := T) p.val (fun i => (args i.1).value c A y i.2)).trans ?_
    funext j
    change (B.primitive p.val j).run _ = (B.primitive p.val j).run _
    exact congrArg (B.primitive p.val j).run (funext fun i => congrFun (args i.1).value_comm i.2)
  | _, .zero _ => map_zero _
  | _, .add a b => (map_add _ _ _).trans (congrArg₂ (· + ·) a.value_comm b.value_comm)
  | _, .smul a t => (map_smul _ _ _).trans (congrArg ((algebraMap R T (c a)) • ·) t.value_comm)
  | _, .smulScalar a t =>
    (map_smul _ _ _).trans (congrArg₂ (· • ·) a.value_comm t.value_comm)
  | _, .fixed s hs f => by
    rw [g.fixedSort s.val (V.shared_is_fixed s.val hs)]
    exact funext fun j => (f j).value_comm
  | _, .fixedAt s hs f => by
    rw [g.fixedSort s.val hs]
    exact funext fun j => (f j).value_comm

/-- Comparisons are the identity on every coordinate exposed in a fixed scalar expression. -/
theorem TargetScalar.value_comm : ∀ t : V.TargetScalar v k Γ,
    t.value c A y = t.value c B (fun i => g.onCarrier (Γ i).val (y i))
  | .scalar _ => rfl
  | .parameter i _ => congrArg (algebraMap R T) (congrFun g.parameter i)
  | .coordinate s hs t j => by
    have h := t.value_comm
    rw [g.fixedSort s.val (V.shared_is_fixed s.val hs)] at h
    exact congrFun h j
  | .coordinateAt s hs t j => by
    have h := t.value_comm
    rw [g.fixedSort s.val hs] at h
    exact congrFun h j
  | .add a b => congrArg₂ (· + ·) a.value_comm b.value_comm
  | .mul a b => congrArg₂ (· * ·) a.value_comm b.value_comm
end

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
