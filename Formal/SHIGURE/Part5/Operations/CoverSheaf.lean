import Formal.SHIGURE.Part5.Operations.CoverTopology
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# 構成16.12　局所状態の層

## Implementation notes

被覆全体の貼り合わせだけでは開部分への制限を記述できない。頂点と辺の全てに値を置き、始点では遷移を足し終点ではそのまま辺に制限する。頂点の開近傍は全ての接続辺を含むので、この条件は局所的であり mathlib の部分層を与える。
-/

open CategoryTheory Opposite TopologicalSpace
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z}) {M : Type u} [AddCommGroup M] (ξ : K.E → M)

/-- 構成16.12 の被覆の台。開集合は頂点と接続する辺を含む。 -/
def starSpace : TopCat := @TopCat.of (K.V ⊕ K.E) (starTopology K)

/-- 構成16.12 で頂点を含む開集合はその接続辺を含む。 -/
theorem incident_mem {U : Opens (starSpace K)} (v : K.V)
    (hv : Sum.inl v ∈ U) (e : K.E) (he : K.s e = v ∨ K.t e = v) : Sum.inr e ∈ U :=
  (isOpen_starTopology_iff K _).mp U.isOpen v hv ((edge_mem K _ _).mpr he)

/-- 構成16.12 の各開集合上のアフィン遷移条件。両端が見えるときは
辺に同じ値を与えるので、二つの局所状態が指定の遷移で対応する。 -/
def stateLaw : TopCat.LocalPredicate (fun _ : starSpace K => M) where
  pred {U} p := ∀ (e : K.E) (he : Sum.inr e ∈ U),
    (∀ hs : Sum.inl (K.s e) ∈ U, p ⟨Sum.inr e,he⟩ = p ⟨Sum.inl (K.s e),hs⟩ + ξ e) ∧
    (∀ ht : Sum.inl (K.t e) ∈ U, p ⟨Sum.inr e,he⟩ = p ⟨Sum.inl (K.t e),ht⟩)
  res i _ hp e he :=
    ⟨fun hs => (hp e (i.le he)).1 (i.le hs), fun ht => (hp e (i.le he)).2 (i.le ht)⟩
  locality p h e he := by
    constructor
    · intro hs
      obtain ⟨V,hv,_,hp⟩ := h ⟨Sum.inl (K.s e),hs⟩
      exact (hp e (incident_mem K _ hv _ (.inl rfl))).1 hv
    · intro ht
      obtain ⟨V,hv,_,hp⟩ := h ⟨Sum.inl (K.t e),ht⟩
      exact (hp e (incident_mem K _ hv _ (.inr rfl))).2 hv

/-- 構成16.12 の状態の層。係数には原始関係による商を用いることができる。 -/
def stateSheaf := TopCat.subsheafToTypes (stateLaw K ξ)

/-- 構成16.12 の状態の層の開集合上の切断。 -/
abbrev States (U : Opens (starSpace K)) := (stateSheaf K ξ).presheaf.obj (op U)

variable {U : Opens (starSpace K)}

/-- 構成16.12 の切断を点で評価する。 -/
def stateAt (p : States K ξ U) (x : U) : M := p.val x

/-- 構成16.12 の層の切断の構成条件は各辺のアフィン遷移の二式。 -/
theorem stateLaw_iff (p : U → M) :
    (stateLaw K ξ).pred (U := U) p ↔ ∀ (e : K.E) (he : Sum.inr e ∈ U),
    (∀ hs : Sum.inl (K.s e) ∈ U, p ⟨Sum.inr e,he⟩ = p ⟨Sum.inl (K.s e),hs⟩ + ξ e) ∧
    (∀ ht : Sum.inl (K.t e) ∈ U, p ⟨Sum.inr e,he⟩ = p ⟨Sum.inl (K.t e),ht⟩) := Iff.rfl

/-- 構成16.12 の層の切断は点での値で決まる。 -/
theorem states_ext {p q : States K ξ U}
    (h : ∀ x, stateAt K ξ p x = stateAt K ξ q x) : p = q :=
  Subtype.ext (funext h)

/-- 構成16.12 の層の制限は小さい開集合上の値を保つ。 -/
theorem stateAt_res {V : Opens (starSpace K)} (i : V ⟶ U)
    (p : States K ξ U) (x : V) :
    stateAt K ξ ((stateSheaf K ξ).presheaf.map i.op p) x = stateAt K ξ p (i x) := rfl

/-- 構成16.12 の局所切断の制約を、切断の値について取り出す。 -/
theorem stateAt_law (p : States K ξ U) (e : K.E) (he : Sum.inr e ∈ U) :
    (∀ hs : Sum.inl (K.s e) ∈ U,
      stateAt K ξ p ⟨Sum.inr e,he⟩ = stateAt K ξ p ⟨Sum.inl (K.s e),hs⟩ + ξ e) ∧
    (∀ ht : Sum.inl (K.t e) ∈ U,
      stateAt K ξ p ⟨Sum.inr e,he⟩ = stateAt K ξ p ⟨Sum.inl (K.t e),ht⟩) :=
  (stateLaw_iff K ξ _).mp p.property e he

end SHIGURE.Diagnostic.Operation
