import Formal.SHIGURE.Part3.SemanticChanges.WrittenStagePrograms

/-!
# Normalization of the original variables and primitive symbols

The whole argument family of each named primitive is the identity wire. It therefore
recovers the model's actual operation, relation, or guard at arbitrary arity, even
when the input lacks maps to the individual factors.
-/

open CategoryTheory

universe u v w t h d hp dp l

namespace SHIGURE.SemanticChanges.WrittenStage

open CanonicalPrimitive ActualPrimitivePredicate ProgramTerm

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
variable {r : StructureRule.{u,v,w,t,h,d} S C O} {B : O}
variable (M : Mode.{u,v,w,t,h,d,hp,dp} r B)

/-- Gathering succeeds precisely when each original position has its indicated value. -/
theorem collect_eq_some_iff {K : Type u} {A : K → Type l} {Δ : List K}
    (f : ∀ {a}, Var Δ a → Option (A a)) (v : Assignment A Δ) :
    collect Δ (@f) = some v ↔ ∀ {a} (i : Var Δ a), f i = some (v i) := by
  constructor
  · induction Δ with
    | nil => intro _ _ i; exact nomatch i
    | cons s Δ ih =>
      intro h
      cases hh : f .here with
      | none => simp [collect, hh] at h
      | some a =>
        cases ht : collect Δ (fun i => f (.there i)) with
        | none => simp [collect, hh, ht] at h
        | some b =>
          have hv : Assignment.cons a b = v := by simpa only [collect, hh, ht, Option.some.injEq] using h
          subst v
          intro c i
          cases i with
          | here => exact hh
          | there i => exact ih (fun j => f (.there j)) b ht i
  · intro h
    have eq : @f = (fun {a} (i : Var Δ a) => some (v i)) := by funext a i; exact h i
    rw [eq]
    exact collect_some v

/-- Lifting the full placement through a binder keeps all original positions. -/
theorem Positions.lift_identity {K : Type u} (Γ : List K) (a : K) :
    (@Positions.lift _ Γ Γ (fun i => some i) a) = (fun {s} (i : Var (a :: Γ) s) => some i) := by
  funext s i
  cases i <;> rfl

/-- Placing a term on its original input reproduces the written syntax, including strict binders. -/
theorem placeTerm_id {Γ : List S.SortType} {s : S.SortType} (t : Term S Γ s) :
    placeTerm t (fun i => some i) = some t := by
  induction t with
  | var i => rfl
  | app op args ih =>
    have hc := collect_some (⟨@args⟩ : Assignment (Term S _) op.arity.inputs)
    simp only [placeTerm, ih, hc, Option.map_some]
  | letBind init body hi hb =>
    simp only [placeTerm, Positions.lift_identity, hi, hb]

/-- A functional computation is determined by its graph on all generalized inputs. -/
theorem stageValue_ext {D : Type*} [Category* D] {X Y : D} {p q : StageValue X Y}
    (h : ∀ {Z : D} (x : Z ⟶ X) (y : Z ⟶ Y), p.holds x y ↔ q.holds x y) : p = q := by
  cases p with
  | mk ph pr pf =>
    cases q with
    | mk qh qr qf =>
      have eq : @ph = @qh := by funext Z x y; exact propext (h x y)
      cases eq
      rfl

/-- A complete ordered tuple placed before a primitive leaves its all-stage graph unchanged. -/
theorem identity_comp_stageValue {D : Type*} [Category* D] {X Y : D} (p : StageValue X Y) :
    (StageValue.ofTotal (𝟙 X)).comp p = p := by
  apply stageValue_ext
  intro Z x y
  change (∃ z, x ≫ 𝟙 X = z ∧ p.holds z y) ↔ p.holds x y
  simp

/-- A sequential computation always requires its first stage to have a value. -/
theorem comp_domain_le {D : Type*} [Category* D] {X Y Z : D} (p : StageValue X Y) (q : StageValue Y Z) :
    (p.comp q).domain ≤ p.domain := by
  rintro _ _ ⟨_, y, hy, _⟩
  exact ⟨y, hy⟩

/-- The full-context binder branch retains the initializer's domain on every generalized input. -/
theorem boundOperands_domain_le {Γ : List S.SortType} {X : r.Ambient} (e : View r B Γ X)
    (a s : S.SortType) (v : StageValue X (Carrier r B a)) (b : StageValue (Input r B (a :: Γ)) (Carrier r B s))
    {p : StageValue X (Carrier r B s)} (h : boundOperands M e a v b = some p) : p.domain ≤ v.domain := by
  classical
  unfold boundOperands at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact strictBind_domain_le v b _ _ (by assumption)

/-- Reading the only variable of a unary profile uses the specified unary coordinate. -/
theorem foldTerm_here (s : S.SortType) :
    foldTerm M (.var (.here : Var [s] s)) (View.actual r B [s]) =
      some (StageValue.ofTotal ((r.unaryIso s).hom.app (r.carrier B))) := by
  change (readPosition M _ _).map StageValue.ofTotal = _
  rw [readPosition_here]
  rfl

/-- Every original primitive is read by its own full graph, with no per-factor projections. -/
theorem foldTerm_primitive (op : Operation S) :
    foldTerm M (Term.primitive op) (View.actual r B op.arity.inputs) = some (primitive r B op) := by
  let vars : Assignment (Var op.arity.inputs) op.arity.inputs := ⟨fun i => i⟩
  let args : Assignment (Term S op.arity.inputs) op.arity.inputs := ⟨fun i => .var i⟩
  have hc : collect _ (fun i => placeTerm (args i) (fun j => some j)) = some args := collect_some args
  have hv : collect _ (fun i => asVariable (args i)) = some vars := collect_some vars
  unfold foldTerm Term.primitive
  rw [foldTermAt]
  rw [hc]
  simp only [operands, hv]
  change ((wire M (View.actual r B _) (fun i => i)).map StageValue.ofTotal).map
    (·.comp (primitive r B op)) = _
  rw [wire_identity]
  exact congrArg some (identity_comp_stageValue _)

/-- The original relation formula represents the entire named subobject. -/
theorem foldFormula_relation (j : S.Rel) :
    foldFormula M (.atom (.rel j (fun i => i))) (View.actual r B _) =
      some (StageValue.monoSieve (r.relation B j)) := by
  change (wire M (View.actual r B _) (fun i => i)).map _ = _
  rw [wire_identity]
  apply congrArg some
  ext Z x
  change Factors (x ≫ 𝟙 _) _ ↔ Factors x _
  rw [Category.comp_id]

/-- The original domain formula represents the primitive's actual designated domain. -/
theorem foldFormula_domain (j : S.Partial) :
    foldFormula M (.atom (.domain j (fun i => i))) (View.actual r B _) =
      some (StageValue.monoSieve (r.domain B j)) := by
  change (wire M (View.actual r B _) (fun i => i)).map _ = _
  rw [wire_identity]
  apply congrArg some
  ext Z x
  change Factors (x ≫ 𝟙 _) _ ↔ Factors x _
  rw [Category.comp_id]

end SHIGURE.SemanticChanges.WrittenStage
