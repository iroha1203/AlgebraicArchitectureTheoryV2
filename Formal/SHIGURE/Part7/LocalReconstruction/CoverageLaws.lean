import Formal.SHIGURE.Part7.LocalReconstruction.CoverageCompletion
import Formal.SHIGURE.Part7.LocalReconstruction.NativeReconstruction

/-! # Complete observations and all required Laws (Proposition 19.14)

Test sequents on the union itself. At no stage of gluing or of the
structural completion test did we filter by these sequents. Compare the
tests with the three independent conditions of Construction 22.1 and
recover the unique model by Theorem 22.2.

## Implementation notes

The Laws of Proposition 19.14 must be checked on the common union, even if no
individual source contains enough data to evaluate one of them. Evaluating only in a
preselected model would presuppose the recovery result of Theorem 22.2.
-/

noncomputable section

universe u w t

namespace SHIGURE.Reconstruction.Coverage

open Observation

variable {I : Type w}

section Tests

variable {σ : Signature.{u}} {F : Frame σ}
  (D : Reports I (Item.Answer (F := F))) {Γ : List σ.SortType} {s : σ.SortType}

/-- Evaluation on the reported graphs, including strict binding. -/
def evaluates : {Γ : List σ.SortType} → {s : σ.SortType} →
    Term σ Γ s → Assignment F.carrier Γ → F.carrier s → Prop
  | _, _, .var i, e, y => e i = y
  | _, _, .app o args, e, y =>
    ∃ x : Assignment F.carrier o.arity.inputs,
      (∀ {r} (i : Var o.arity.inputs r), evaluates (args i) e (x i)) ∧ Graph D o x y
  | _, _, @Term.letBind _ _ r _ init body, e, y =>
    ∃ x : F.carrier r, evaluates init e x ∧ evaluates body (.cons x e) y

/-- Atomic tests refer only to the joined entries. -/
def atom (p : Atomic σ Γ) (e : Assignment F.carrier Γ) : Prop :=
  match p with
  | .eq i j => e i = e j
  | .rel r ρ => Seen D (.relation r (e.pull ρ)) ⟨true⟩
  | .domain p ρ => e.pull ρ ∈ Domain D p
  | .graph o ρ i => Graph D o (e.pull ρ) (e i)

/-- Evaluate the positive connectives and existential witnesses on the joined atomic reports. -/
def holds : {Γ : List σ.SortType} → Formula σ Γ → Assignment F.carrier Γ → Prop
  | _, .atom p, e => atom D p e
  | _, .truth, _ => True
  | _, .falsehood, _ => False
  | _, .conj p q, e => holds p e ∧ holds q e
  | _, .disj p q, e => holds p e ∨ holds q e
  | _, @Formula.ex _ _ r p, e => ∃ x : F.carrier r, holds p (.cons x e)

/-- An independent test of every designated input in the completed record. -/
def checks (l : Law σ) : Prop :=
  ∀ e, holds D l.input e → holds D l.conclusion e

namespace Full

variable {D} (h : Full D) (g : Structural D)

include g

/-- Term evaluation agrees with the reduced primitive tables, including strict binding. -/
theorem evaluates_iff (a : Term σ Γ s) (e : Assignment F.carrier Γ) (y : F.carrier s) :
    evaluates D a e y ↔ Primitive.evaluates h.primitive a e y := by
  induction a with
  | var => rfl
  | app o args ih =>
    refine exists_congr fun x => and_congr ?_ ?_
    · simp only [ih]
    · exact (congrFun (congrFun (h.graph_eq g o).symm x) y).to_iff
  | letBind a b ha hb => exact exists_congr fun x => and_congr (ha e x) (hb (.cons x e) y)

/-- Reduction preserves each atomic test on the source data. -/
theorem atom_iff (p : Atomic σ Γ) (e : Assignment F.carrier Γ) :
    atom D p e ↔ Primitive.atom h.primitive p e := by
  cases p with
  | eq => rfl
  | rel r ρ => exact (h.relation_iff r _).symm
  | domain p ρ => exact Set.ext_iff.mp (h.domain_eq p).symm (e.pull ρ)
  | graph o ρ i => exact (congrFun (congrFun (h.graph_eq g o).symm (e.pull ρ)) (e i)).to_iff

/-- Induction on the positive syntax transfers satisfaction to the primitive reading. -/
theorem holds_iff (p : Formula σ Γ) (e : Assignment F.carrier Γ) :
    holds D p e ↔ Primitive.holds h.primitive p e := by
  induction p with
  | atom p => exact h.atom_iff g p e
  | truth | falsehood => rfl
  | conj p q hp hq => exact and_congr (hp e) (hq e)
  | disj p q hp hq => exact or_congr (hp e) (hq e)
  | ex p hp => exact exists_congr fun x => hp (.cons x e)

/-- The independent sequent test agrees with the Law test of Construction 22.1. -/
theorem checks_iff (l : Law σ) : checks D l ↔ Primitive.satisfies h.primitive l := by
  exact forall_congr' fun e => imp_congr (h.holds_iff g _ e) (h.holds_iff g _ e)

/-- The world assembled from the union satisfies precisely the checked Laws. -/
theorem checks_world (l : Law σ) (z : Names F) :
    checks D l ↔ l.Holds (h.world g z).model := by
  rw [h.model]
  exact (h.checks_iff g l).trans (Primitive.satisfies_assemble _ _ l)

end Full

end Tests

variable {T : Theory.{u}} {F : Frame T.signature}
  (P : I → Observation.Presentation F) (z : Names F) (h : Full (reports P z))

/-- The local object obtained by forgetting exactly the redundant fields.
The background is tested separately in the following comparison. -/
def tables (g : Structural (reports P z)) (laws : ∀ n, checks (reports P z) (T.law n)) :
    LocalModel T :=
  ⟨F.carrier,h.primitive,h.valid g,fun n => (h.checks_iff g _).mp (laws n)⟩

/-- Proposition 19.14. All the restrictions are the reading of a unique
model on the prescribed carriers. It is realized by a structural completion
and its underlying structure is uniquely forced by the records alone. -/
theorem reconstruction (g : Structural (reports P z))
    (references : ∀ i, h.world g z ∈ (P i).background)
    (laws : ∀ n, checks (reports P z) (T.law n)) :
    let L := tables P z h g laws
    (∃! A : Model T, LocalModel.read A = L) ∧
    (∃! a : World F, a.slot = z ∧ a ∈ (union P).Comp) ∧
    ∀ a : World F, a.slot = z → a ∈ (union P).Comp → a.model = L.assemble.obj := by
  refine ⟨LocalModel.unique_model _,(completion_iff P z h).mp ⟨g,references⟩,?_⟩
  intro a ha m
  exact h.unique_structure g (a := a) (ha ▸ ((union_iff P a).mp m).2)

/-- The converse, testing the Laws only on the actual structural
completion. No additional hypothesis on a preferred assignment of
individual witnesses is needed. -/
theorem criterion :
    ((∃ g : Structural (reports P z), ∀ i, h.world g z ∈ (P i).background) ∧
      ∀ n, checks (reports P z) (T.law n)) ↔
      ∃! a : World F, a.slot = z ∧ a ∈ (union P).Comp ∧ T.Holds a.model := by
  constructor
  · rintro ⟨⟨g,hb⟩,laws⟩
    have hm : h.world g z ∈ (union P).Comp := by
      rw [union_iff,h.slot]
      exact ⟨hb,h.realizes g z⟩
    refine ⟨h.world g z,⟨h.slot g z,hm,fun n => (h.checks_world g _ z).mp (laws n)⟩,?_⟩
    intro a ha
    exact ((completion_iff P z h).mp ⟨g,hb⟩).unique ⟨ha.1,ha.2.1⟩ ⟨h.slot g z,hm⟩
  · rintro ⟨a,⟨ha,m,laws⟩,_⟩
    obtain ⟨hb,hr⟩ := (union_iff P a).mp m
    rw [ha] at hr
    have g := hr.structural h
    have eq : h.world g z = a :=
      World.ext ((h.model g z).trans (h.unique_structure g hr).symm) ((h.slot g z).trans ha.symm)
    refine ⟨⟨g,eq.symm ▸ hb⟩,fun n => (h.checks_world g _ z).mpr ?_⟩
    rw [eq]
    exact laws n

/-- The Chapter 19 many-source join also retains its common reference
background, even when the selected sources are empty. -/
theorem source_completion (S : Sources.{u,w,t} F I) (J : Set I)
    (h : Full (reports (fun i : J => S.single i.val) z))
    (g : Structural (reports (fun i : J => S.single i.val) z))
    (b : h.world g z ∈ S.background) :
    ∃! a : World F, a.slot = z ∧ a ∈ (S.join J).Comp := by
  let P := fun i : J => S.single i.val
  have m : h.world g z ∈ (union P).Comp := by
    rw [union_iff,h.slot]
    exact ⟨fun _ => b,h.realizes g z⟩
  refine ⟨_,⟨h.slot g z,(mem_sources S J _).mpr ⟨b,m⟩⟩,?_⟩
  intro a ha
  exact ((completion_iff P z h).mp ⟨g,fun _ => b⟩).unique
    ⟨ha.1,((mem_sources S J _).mp ha.2).2⟩ ⟨h.slot g z,m⟩

end SHIGURE.Reconstruction.Coverage
