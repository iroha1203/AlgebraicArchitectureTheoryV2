import Formal.SHIGURE.Part7.LocalReconstruction.FiniteTables
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFibers

/-! # Evaluating a record with a chosen endpoint identification (§22.3)

The graph takes *every* marked record as input. The graph and membership
tables precede the condition on allowed values. Reconstruction only needs
the original invariance on marked comparisons. Thus evaluation may depend
on the chosen identification, even when the underlying change is fixed.

## Implementation notes

The evaluation in Equation (22.5) is an invariant on the entire marked category.
Representing only the admissible fiber would not determine the values of excluded
candidates and would hide the role of the subset of allowed values in the second
pullback.
-/

noncomputable section

universe u v w z k l m n

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Limits ConstrainedChanges

/-- The primitive evaluation graph, the comparison condition and the
independent table of allowed values from Setting 22.4. -/
structure EvaluationTables (X : Type u) [Category.{v} X] (E : Type k) where
  /-- Every input has a value, before restricting to admissible values. -/
  graph : MapTable (fun _ : Unit => X) (fun _ => E)
  /-- Membership in the given set V, independently of the evaluation graph. -/
  membership : Tables (fun _ : E => Prop)
  /-- Comparison invariance of the primitive output at the given mark. -/
  invariant : ∀ {x y : X}, (x ⟶ y) → graph.apply () x = graph.apply () y

namespace EvaluationTables

variable {X : Type u} [Category.{v} X] {E : Type k} (t : EvaluationTables X E)

/-- The condition at a fixed coefficient. -/
def allowed : Set E := t.membership.value

/-- The primitive evaluation as a functor, before the second pullback of Construction 8.8. -/
def evaluation : X ⥤ Discrete E where
  obj x := ⟨t.graph.apply () x⟩
  map f := Discrete.eqToHom (t.invariant f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- On a coefficient arrow only a forward inclusion of membership is required. -/
def promotes {Y : Type w} [Category.{z} Y] {D : Type l}
    (s : EvaluationTables Y D) (q : E → D) : Prop :=
  ∀ e, t.membership.value e → s.membership.value (q e)

/-- Read a general set-valued evaluation. The input of `P` is the unrestricted
marked groupoid, before any condition on the returned value. -/
def read {Y : Type w} [Category.{z} Y] (P : Y ⥤ X) (A : X ⥤ Discrete E) (V : Set E) :
    EvaluationTables Y E where
  graph := MapTable.read (fun _ y => (A.obj (P.obj y)).as)
  membership := Tables.read V
  invariant f := by
    rw [MapTable.apply_read,MapTable.apply_read]
    exact Discrete.eq_of_hom (A.map (P.map f))

variable {Y : Type w} [Category.{z} Y] (N : X ⥤ Y) (P : Y ⥤ X)
  (u : N ⋙ P ≅ 𝟭 X) (A : X ⥤ Discrete E) (V : Set E)

/-- Each value in the local graph is exactly the prescribed primitive evaluation. -/
theorem graph_iff (y : Y) (e : E) :
    (read P A V).graph.graph () y e ↔ (A.obj (P.obj y)).as = e := Iff.rfl

/-- Equation (22.5) on the entire fixed input, after assembling its mark. -/
theorem value (y : Y) :
    ((read P A V).evaluation.obj y).as = (A.obj (P.obj y)).as :=
  ((read P A V).graph.graph_iff _ _ _).mp rfl

include u in
/-- Equality of evaluation uses comparison invariance, including any
change of name in the reading and assembly round trip. -/
theorem value_read (x : X) :
    ((read P A V).evaluation.obj (N.obj x)).as = (A.obj x).as := by
  rw [value]
  exact Discrete.eq_of_hom (A.map (u.hom.app x))

include u in
/-- Membership is both preserved and reflected at this coefficient. -/
theorem allowed_iff (x : X) :
    ((read P A V).evaluation.obj (N.obj x)).as ∈ (read P A V).allowed ↔
      (A.obj x).as ∈ V := by
  rw [value_read N P u A V]
  rfl

/-- The naturality cell of the second pullback, derived from the graph. -/
def square : N ⋙ (read P A V).evaluation ≅ A ⋙ 𝟭 (Discrete E) :=
  NatIso.ofComponents (fun x =>
    eqToIso (Discrete.ext (value_read N P u A V x))) (by intros; subsingleton)

end EvaluationTables

namespace Evaluated

variable {X : Type u} [Groupoid.{v} X] {Y : Type w} [Groupoid.{z} Y]
  {E : Type k} (N : X ⥤ Y) (P : Y ⥤ X) (u : N ⋙ P ≅ 𝟭 X) (A : X ⥤ Discrete E) (V : Set E)

/-- The actual evaluation pullback on independently specified local records. -/
abbrev Local := EvaluatedFiber (EvaluationTables.read P A V).evaluation
  (EvaluationTables.read P A V).allowed

/-- Read each marked record and keep the *same* element of V. -/
def reading : EvaluatedFiber A V ⥤ Local P A V :=
  pullbackMap N (𝟭 (Discrete E)) (𝟭 (Discrete V))
    (EvaluationTables.square N P u A V) (Iso.refl _)

/-- An equivalence before testing V now gives an equivalence of the
actual evaluated groupoids, with all value witnesses. -/
theorem isEquivalence [N.IsEquivalence] : (reading N P u A V).IsEquivalence :=
  Pullback.isEquivalence N (𝟭 (Discrete E)) (𝟭 (Discrete V))
    (EvaluationTables.square N P u A V) (Iso.refl _)

/-- Both the original identification and the allowed value travel with the record. -/
theorem components (x : EvaluatedFiber A V) :
    ((reading N P u A V).obj x).fst = N.obj x.fst ∧
      ((reading N P u A V).obj x).snd.as.val = x.snd.as.val :=
  ⟨rfl,rfl⟩

/-- A comparison is sent to its given record map, without changing the value. -/
theorem map {x y : EvaluatedFiber A V} (f : x ⟶ y) :
    ((reading N P u A V).map f).fst = N.map f.fst ∧
      ((reading N P u A V).map f).snd = f.snd :=
  ⟨rfl,rfl⟩

/-- Assembly uses the original evaluation of every assembled marked object. -/
def assemblySquare : P ⋙ A ≅ (EvaluationTables.read P A V).evaluation ⋙ 𝟭 (Discrete E) :=
  NatIso.ofComponents (fun y => eqToIso
    (Discrete.ext (EvaluationTables.value P A V y).symm)) (by intros; subsingleton)

/-- Keep the same value while assembling the local marked record. -/
def assembly : Local P A V ⥤ EvaluatedFiber A V :=
  pullbackMap P (𝟭 (Discrete E)) (𝟭 (Discrete V))
    (assemblySquare P A V) (Iso.refl _)

/-- The marked round trip is a comparison in the evaluation fiber since
the values are equal in the very same discrete set. -/
def restore : reading N P u A V ⋙ assembly P A V ≅ 𝟭 (EvaluatedFiber A V) :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (u.app x.fst)
    (Iso.refl _) (Subsingleton.elim _ _)) (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · exact u.hom.naturality f.fst
      · exact Subsingleton.elim _ _)

variable (v : P ⋙ N ≅ 𝟭 Y)

/-- The inverse comparison in the second pullback uses the counit at the marked input and
leaves the allowed value unchanged. -/
def recover : assembly P A V ⋙ reading N P u A V ≅ 𝟭 (Local P A V) :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (v.app x.fst)
    (Iso.refl _) (Subsingleton.elim _ _)) (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · exact v.hom.naturality f.fst
      · exact Subsingleton.elim _ _)

/-- The two directions are the prescribed assembly and reading. -/
def equivalence : Local P A V ≌ EvaluatedFiber A V :=
  CategoryTheory.Equivalence.mk (assembly P A V) (reading N P u A V)
    (recover N P u A V v).symm (restore N P u A V)

end Evaluated

namespace Endpoint

variable {C : Type u} [Groupoid.{v} C] {M : Type m} [Category.{n} M]
  (F : C ⥤ M) (a : M) {E : Type k} (A : EndpointFiber F a ⥤ Discrete E) (V : Set E)

/-- Equation (22.6), retaining precisely the comparisons with the correct
fixed identification and the same value in V. -/
def comparisons (x y : ConditionalFiber F a A V) : (x ⟶ y) ≃
    {f : x.fst.fst ⟶ y.fst.fst // F.map f ≫ y.fst.iso.hom = x.fst.iso.hom ∧
      y.snd.as = x.snd.as} where
  toFun f := ⟨f.fst.fst,endpointFiber_hom_condition _ _ f.fst,
    (Discrete.eq_of_hom f.snd).symm⟩
  invFun f := ⟨endpointFiberHom F a f.val f.property.1,Discrete.eqToHom f.property.2.symm,
    Subsingleton.elim _ _⟩
  left_inv _ := CategoricalPullback.hom_ext
    (CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
  right_inv _ := rfl

end Endpoint

end SHIGURE.Reconstruction.Relative
