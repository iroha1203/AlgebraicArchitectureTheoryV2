import Formal.SHIGURE.Part3.SemanticChanges.GenuineProgramDenotations

/-!
# Positive translation formulas on the actual primitive subobjects

Containment is factorization of the displayed monomorphisms. The typed
atom calculation reads the original rule at the variable positions of
the atom. No order or evaluation of compound expressions is supplied.
The image rule for a bound variable is a least-subobject calculation;
it permits local witnesses after gluing in the ambient category.
-/

open CategoryTheory

universe u v w t h d hp dp

namespace SHIGURE.SemanticChanges.ActualPrimitivePredicate

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
variable {r : StructureRule.{u,v,w,t,h,d} S C O}
variable (tests : StructureInputPoints.{u,v,w,t,hp,dp,h,d} r) (B : O)

/-- An actual test arrow lies in a displayed subobject. -/
def Factors {D : Type*} [Category* D] {X Y : D} (g : X ⟶ Y) (p : MonoOver Y) : Prop :=
  ∃ k : X ⟶ p.obj.left, k ≫ p.arrow = g

/-- Order of the actual represented subobjects. -/
def Below {D : Type*} [Category* D] {X : D} (p q : MonoOver X) : Prop := Factors p.arrow q

/-- The typed positions of a tuple at an actual probe. -/
abbrev Tuple (P : tests.Probe) (Γ : List S.SortType) :=
  ∀ i : (s : S.SortType) × Var Γ s, tests.probe.obj P ⟶ r.view.obj (r.carrier B i.1)

/-- The point of the interpreted input specified by the modes' tuple construction. -/
abbrev point {P : tests.Probe} {Γ : List S.SortType} (x : Tuple tests B P Γ) :=
  tests.tuplePoint P Γ (r.carrier B) x

/-- Substitute exactly the variables written in the atom. -/
def select {P : tests.Probe} {Γ Δ : List S.SortType} (ρ : Renaming Δ Γ)
    (x : Tuple tests B P Γ) : Tuple tests B P Δ :=
  fun i => x ⟨i.1, ρ i.2⟩

/-- An actual input arrow realizes the declared substitution of variable
positions. Tuple detection is used only to determine this arrow. -/
def Reindexes {Γ Δ : List S.SortType} (ρ : Renaming Δ Γ)
    (g : (r.input Γ).obj (r.carrier B) ⟶ (r.input Δ).obj (r.carrier B)) : Prop :=
  ∀ (P : tests.Probe) (x : Tuple tests B P Γ),
    point tests B x ≫ g = point tests B (select tests B (@ρ) x)

/-- An actual coordinate morphism, required only at the occurrence where
the variable is read. -/
def Reads {Γ : List S.SortType} {s : S.SortType} (i : Var Γ s)
    (g : (r.input Γ).obj (r.carrier B) ⟶ r.view.obj (r.carrier B s)) : Prop :=
  ∀ (P : tests.Probe) (x : Tuple tests B P Γ), point tests B x ≫ g = x ⟨s,i⟩

/-- The positions determine a representable substitution uniquely. -/
theorem reindexes_unique {Γ Δ : List S.SortType} (ρ : Renaming Δ Γ)
    {f g : (r.input Γ).obj (r.carrier B) ⟶ (r.input Δ).obj (r.carrier B)}
    (hf : Reindexes tests B (@ρ) f) (hg : Reindexes tests B (@ρ) g) : f = g :=
  tests.tuplePoint_ext Γ (r.carrier B) (fun P x => (hf P x).trans (hg P x).symm)

/-- An actual subobject is the pullback precisely when it has the correct
factorizations from every ambient object. -/
def InverseImage {D : Type*} [Category* D] {X Y : D} (g : X ⟶ Y)
    (p : MonoOver Y) (q : MonoOver X) : Prop :=
  ∀ (Z : D) (z : Z ⟶ X), Factors z q ↔ Factors (z ≫ g) p

/-- The displayed graph of any named operation. The partial case uses the
same domain factor for definedness and the output value. -/
def operation (op : Operation S) {Z : r.Ambient}
    (x : Z ⟶ (r.input op.arity.inputs).obj (r.carrier B))
    (y : Z ⟶ r.view.obj (r.carrier B op.arity.output)) : Prop :=
  match op with
  | .total f => x ≫ r.total B f = y
  | .quantity q => x ≫ r.quantity B q = y
  | .partialOp p => ∃ k : Z ⟶ (r.domain B p).obj.left,
      k ≫ (r.domain B p).arrow = x ∧ k ≫ r.partialValue B p = y

/-- Read the actual atom, using the input morphisms specified by its very
own variables. Subobjects are tested on every ambient object, including
in categories where the tuple probes do not detect subobjects. -/
def AtomicLocus {Γ} (a : Atomic S Γ)
    (p : MonoOver ((r.input Γ).obj (r.carrier B))) : Prop :=
  match a with
  | .eq i j => ∃ f g, Reads tests B i f ∧ Reads tests B j g ∧
      ∀ (Z : r.Ambient) (z : Z ⟶ (r.input Γ).obj (r.carrier B)),
        Factors z p ↔ z ≫ f = z ≫ g
  | .rel s vars => ∃ g, Reindexes tests B (@vars) g ∧ InverseImage g (r.relation B s) p
  | .domain s vars => ∃ g, Reindexes tests B (@vars) g ∧ InverseImage g (r.domain B s) p
  | .graph op vars y => ∃ f g, Reindexes tests B (@vars) f ∧ Reads tests B y g ∧
      ∀ (Z : r.Ambient) (z : Z ⟶ (r.input Γ).obj (r.carrier B)),
        Factors z p ↔ operation B op (z ≫ f) (z ≫ g)

/-- The subobject image of the actual binding projection. Factorization of
the whole domain arrow characterizes the image, also for sheaf-local
existence. Only the displayed binder needs a representable projection. -/
def ExistentialImage {Γ s} (p : MonoOver ((r.input (s :: Γ)).obj (r.carrier B)))
    (q : MonoOver ((r.input Γ).obj (r.carrier B))) : Prop :=
  ∃ g : (r.input (s :: Γ)).obj (r.carrier B) ⟶ (r.input Γ).obj (r.carrier B),
    Reindexes tests B (fun i => Var.there i) g ∧
      ∀ m : MonoOver ((r.input Γ).obj (r.carrier B)), Below q m ↔ Factors (p.arrow ≫ g) m

/-- Meaning of the selected written formula. Named unpermuted relations
and domains have their original full subobjects, including in a mode
where tensor tuples only detect linear maps. -/
inductive Denotes : {Γ : List S.SortType} → Formula S Γ →
    MonoOver ((r.input Γ).obj (r.carrier B)) → Prop
  | namedRelation (s : S.Rel) :
      Denotes (.atom (.rel s (fun i => i))) (r.relation B s)
  | namedDomain (s : S.Partial) :
      Denotes (.atom (.domain s (fun i => i))) (r.domain B s)
  | atom {Γ} (a : Atomic S Γ) {p} (meaning : AtomicLocus tests B a p) : Denotes (.atom a) p
  | truth {Γ} {p : MonoOver ((r.input Γ).obj (r.carrier B))}
      (all : ∀ q, Below q p) : Denotes .truth p
  | falsehood {Γ} {p : MonoOver ((r.input Γ).obj (r.carrier B))}
      (none : ∀ q, Below p q) : Denotes .falsehood p
  | conj {Γ} {φ ψ : Formula S Γ} {p q m}
      (left : Denotes φ p) (right : Denotes ψ q)
      (first : Below m p) (second : Below m q)
      (greatest : ∀ t, Below t p → Below t q → Below t m) : Denotes (.conj φ ψ) m
  | disj {Γ} {φ ψ : Formula S Γ} {p q m}
      (left : Denotes φ p) (right : Denotes ψ q)
      (first : Below p m) (second : Below q m)
      (least : ∀ t, Below p t → Below q t → Below m t) : Denotes (.disj φ ψ) m
  | ex {Γ s} {φ : Formula S (s :: Γ)} {p q}
      (body : Denotes φ p) (image : ExistentialImage tests B p q) : Denotes (.ex φ) q

end SHIGURE.SemanticChanges.ActualPrimitivePredicate
