import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAuthoredCharts

/-! # The authored operation language is closed under typed substitution -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.ChartDeclarations

open SHIGURE

variable {V : VertexSignatures} {k : Type u} {v w : Fin V.vertexCount}
variable (C : V.ChartDeclarations)

/-- Renaming of typed arguments retains every operation name. -/
theorem supports_rename {Γ s} (t : SHIGURE.Term (V.partISignature v k) Γ s) :
    ∀ {Δ} (ρ : Renaming Γ Δ), C.supports t → C.supports (t.rename ρ) := by
  induction t with
  | var i => intro Δ ρ _; trivial
  | app op args ih =>
    intro Δ ρ h
    exact ⟨h.1, fun i => ih i ρ (h.2 i)⟩
  | letBind init body hi hb =>
    intro Δ ρ h
    exact ⟨hi ρ h.1, hb ρ.lift h.2⟩

/-- Transport of the argument context has no effect on operation names. -/
theorem supports_castContext {Γ Δ s} (same : Γ = Δ)
    (t : SHIGURE.Term (V.partISignature v k) Γ s) (h : C.supports t) :
    C.supports (t.castContext same) := by
  cases same
  exact h

private theorem supports_letArguments {Λ : List (V.PartISort v)} {s : V.PartISort v} :
    ∀ {Γ : List (V.PartISort v)} (args : ∀ {t}, Var Λ t → SHIGURE.Term (V.partISignature v k) Γ t)
      (body : SHIGURE.Term (V.partISignature v k) (Λ ++ Γ) s),
      (∀ {t} (i : Var Λ t), C.supports (args i)) → C.supports body →
        C.supports (SHIGURE.Term.letArguments args body) := by
  induction Λ with
  | nil =>
    intro Γ args body _ h
    exact h
  | cons a Λ ih =>
    intro Γ args body hargs hbody
    exact ⟨hargs .here, ih
      (fun i => (args (.there i)).rename (fun j => .there j))
      (body.rename (Renaming.moveHead (Γ := Γ) Λ))
      (fun i => C.supports_rename _ _ (hargs (.there i)))
      (C.supports_rename body _ hbody)⟩

/-- Strict substitution introduces only the names of the replacement and
of its argument terms. -/
theorem supports_applyStrict {Γ Λ s} (body : SHIGURE.Term (V.partISignature v k) Λ s)
    (args : ∀ {t}, Var Λ t → SHIGURE.Term (V.partISignature v k) Γ t)
    (hbody : C.supports body) (hargs : ∀ {t} (i : Var Λ t), C.supports (args i)) :
    C.supports (body.applyStrict args) :=
  C.supports_letArguments args _ hargs (C.supports_rename body _ hbody)

/-- An assignment of supported terms in a finite context has a supported
term at every typed variable of the context. -/
theorem supports_finAssignment {Γ : List (V.PartISort v)} :
    ∀ {n} (argSort : Fin n → V.PartISort v)
      (args : ∀ i, SHIGURE.Term (V.partISignature v k) Γ (argSort i)),
      (∀ i, C.supports (args i)) →
      ∀ {t} (i : Var (finContext argSort) t), C.supports (finAssignment argSort args i) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ i
    nomatch i
  | succ n ih =>
    intro argSort args h _ i
    cases i with
    | here => exact h 0
    | there i =>
      exact ih (fun j => argSort j.succ) (fun j => args j.succ) (fun j => h j.succ) i

/-- Closure of a translation is a syntactic property of the replacement
terms at operations in the authored language. -/
def Closed {f : V.PartISort v → V.PartISort w}
    (tr : SHIGURE.Translation (V.partISignature v k) (V.partISignature w k) f) : Prop :=
  ∀ op, C.includesOperation op → C.supports (tr.operation op)

private theorem supports_reindex {f : V.PartISort v → V.PartISort w} {Δ : List (V.PartISort w)} :
    ∀ {Γ : List (V.PartISort v)}
      (args : ∀ {s}, Var Γ s → SHIGURE.Term (V.partISignature w k) Δ (f s)),
      (∀ {s} (i : Var Γ s), C.supports (args i)) →
      ∀ {t} (i : Var (Γ.map f) t), C.supports (Var.reindex f args i) := by
  intro Γ
  induction Γ with
  | nil =>
    intro _ _ _ i
    nomatch i
  | cons a Γ ih =>
    intro args h _ i
    cases i with
    | here => exact h .here
    | there i => exact ih (fun j => args (.there j)) (fun j => h (.there j)) i

/-- The actual term translation preserves membership in the authored
language. -/
theorem supports_translate {f : V.PartISort v → V.PartISort w}
    (tr : SHIGURE.Translation (V.partISignature v k) (V.partISignature w k) f)
    (closed : C.Closed tr) {Γ s} (t : SHIGURE.Term (V.partISignature v k) Γ s)
    (h : C.supports t) : C.supports (tr.term t) := by
  revert h
  induction t with
  | var i => intro _; trivial
  | app op args ih =>
    intro h
    exact C.supports_applyStrict (tr.operation op) _ (closed op h.1)
      (C.supports_reindex (f := f) (fun i => tr.term (args i)) (fun i => ih i (h.2 i)))
  | letBind init body hi hb =>
    intro h
    exact ⟨hi h.1, hb h.2⟩

/-- The interpretation of an empty word preserves its operation support. -/
theorem closed_identity : C.Closed (SHIGURE.Translation.identity (V.partISignature v k)) := by
  intro op h
  exact ⟨h, fun _ => trivial⟩

/-- Genuine composition uses only replacement terms reached by successive
typed substitutions. -/
theorem closed_comp {z : Fin V.vertexCount}
    {f : V.PartISort v → V.PartISort w} {g : V.PartISort w → V.PartISort z}
    (tr : SHIGURE.Translation (V.partISignature v k) (V.partISignature w k) f)
    (tr' : SHIGURE.Translation (V.partISignature w k) (V.partISignature z k) g)
    (h : C.Closed tr) (h' : C.Closed tr') : C.Closed (tr'.comp tr) := by
  intro op allowed
  rw [SHIGURE.Translation.comp_operation]
  exact C.supports_castContext (List.map_map (f := f) (g := g) (l := op.arity.inputs))
    (tr'.term (tr.operation op)) (C.supports_translate tr' h' _ (h op allowed))

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.ChartDeclarations
