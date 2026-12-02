import Formal.SHIGURE.Part3.SemanticChanges.CanonicalPrimitiveInterpretations
import Mathlib.CategoryTheory.Monoidal.Comon_

/-!
# Selected programs evaluated on their actual input words

Construction 7.5 only uses the programs written in the chosen interpretation.
An ordered structural circuit computes both its map on variable positions and
its actual ambient arrow. Hence the map on the presented input is determined
by an epi even in a mode with no detecting generalized tuples.

## Implementation notes

The model selects a mathlib `ComonObj` at each sort where copying or
discarding is available. Each circuit uses the counit or comultiplication
of that selected object and the specified symmetry for permutations.
Positive formulas use actual factorization and universal properties at the
occurrences in their syntax. A computation on detecting tuples can also
justify an individual occurrence.
-/

open CategoryTheory
open scoped MonoidalCategory

universe u v w t h d hp dp

namespace SHIGURE.SemanticChanges.CanonicalPrimitive

namespace Intrinsic

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
variable (r : StructureRule.{u,v,w,t,h,d} S C O) (B : O)

/-- Realized carrier at one sort of the selected model. -/
abbrev SortObject (s : S.SortType) := r.view.obj (r.carrier B s)

/-- Realized input of the selected model at its actual ordered profile. -/
abbrev Input (Γ : List S.SortType) := (r.input Γ).obj (r.carrier B)

/-- The ordered tensor word before passing to the mode's quotient input. -/
abbrev Word (Γ : List S.SortType) := orderedCarrierWord r (Γ.map (r.carrier B))

/-- A standard comonoid object chosen explicitly at a carrier or a testing stage. -/
abbrev Comonoid {V : Type*} [Category* V] [MonoidalCategory V] (X : V) := ComonObj X

/-- A licensed symmetry fixes the diagonal of a copied carrier. -/
def Commutes {V : Type*} [Category* V] [MonoidalCategory V] [SymmetricCategory V]
    (X : V) [Comonoid X] : Prop :=
  ComonObj.comul (X := X) ≫ (β_ X X).hom = ComonObj.comul

/-- Every permitted input point preserves the indicated copy and discard
maps when such a structure has been licensed on the output carrier. -/
def PreservesComonoid {V : Type*} [Category* V] [MonoidalCategory V]
    {X Y : V} [Comonoid X] [Comonoid Y] (x : X ⟶ Y) : Prop :=
  x ≫ ComonObj.counit = ComonObj.counit ∧
    x ≫ ComonObj.comul = ComonObj.comul ≫ (x ⊗ₘ x)

/-- Structural operations of this realization. Use the empty choice for
a mode interpreting just ordered inputs and named primitives. -/
structure Structure where
  probe : Option (StructureInputPoints.{u,v,w,t,hp,dp,h,d} r)
  symmetry : Option (@SymmetricCategory r.Ambient _ r.monoidal)
  copying (s : S.SortType) : Option (@Comonoid r.Ambient _ r.monoidal (SortObject r B s))

/-- The ordered convention uses identities, composition and named primitives. -/
def ordered : Structure.{u,v,w,t,h,d,hp,dp} r B := ⟨none, none, fun _ => none⟩

variable {r B} (F : Structure.{u,v,w,t,h,d,hp,dp} r B)

/-- A structural circuit acts on the ordered tensor word and the original
positions simultaneously. The explicit licenses refer to the same
structural convention at all nodes. -/
inductive Circuit : List S.SortType → List S.SortType → Type (max u h d)
  | identity (Γ) : Circuit Γ Γ
  | cons (s : S.SortType) {Γ Δ} (p : Circuit Γ Δ) : Circuit (s :: Γ) (s :: Δ)
  | swap (s a : S.SortType) (Γ) (sym : @SymmetricCategory r.Ambient _ r.monoidal)
      (chosen : F.symmetry = some sym) : Circuit (s :: a :: Γ) (a :: s :: Γ)
  | drop (s : S.SortType) (Γ) (cm : @Comonoid r.Ambient _ r.monoidal (SortObject r B s))
      (chosen : F.copying s = some cm) : Circuit (s :: Γ) Γ
  | copy (s : S.SortType) (Γ) (cm : @Comonoid r.Ambient _ r.monoidal (SortObject r B s))
      (chosen : F.copying s = some cm) (sym : @SymmetricCategory r.Ambient _ r.monoidal)
      (chosenSym : F.symmetry = some sym)
      (comm : letI := r.monoidal; letI := sym; letI := cm; Commutes (SortObject r B s)) :
      Circuit (s :: Γ) (s :: s :: Γ)
  | comp {Γ Δ Λ} (p : Circuit Γ Δ) (q : Circuit Δ Λ) : Circuit Γ Λ

variable {F}

/-- Swap two successive positions, including two occurrences of the same sort. -/
def swapPosition {s a : S.SortType} {Γ : List S.SortType} : Renaming (a :: s :: Γ) (s :: a :: Γ)
  | _, .here => .there .here
  | _, .there .here => .here
  | _, .there (.there i) => .there (.there i)

/-- Both outputs of a copy refer to the very same input position. -/
def copyPosition {s : S.SortType} {Γ : List S.SortType} : Renaming (s :: s :: Γ) (s :: Γ)
  | _, .here => .here
  | _, .there i => i

/-- The positions read by an actual structural circuit. -/
def Circuit.positions {Γ Δ : List S.SortType} (p : Circuit F Γ Δ) : Renaming Δ Γ :=
  match p with
  | .identity _ => fun i => i
  | .cons _ q => Renaming.lift (@q.positions)
  | .swap _ _ _ _ _ => fun i => swapPosition i
  | .drop _ _ _ _ => fun i => .there i
  | .copy _ _ _ _ _ _ _ => fun i => copyPosition i
  | .comp p q => fun i => p.positions (q.positions i)

/-- Compute the ambient arrow of the same ordered circuit using the
unitors, associators, specified symmetry and chosen comonoid maps. -/
noncomputable def Circuit.map {Γ Δ : List S.SortType} (p : Circuit F Γ Δ) :
    Word r B Γ ⟶ Word r B Δ := by
  letI := r.monoidal
  induction p with
  | identity _ => exact 𝟙 _
  | cons s _ ih => exact (SortObject r B s) ◁ ih
  | swap s a Γ sym _ =>
    letI := sym
    exact (α_ _ _ _).inv ≫ ((β_ (SortObject r B s) (SortObject r B a)).hom ▷ Word r B Γ) ≫ (α_ _ _ _).hom
  | drop s Γ cm _ =>
    letI := cm
    exact (ComonObj.counit (X := SortObject r B s) ▷ Word r B Γ) ≫ (λ_ _).hom
  | copy s Γ cm _ _ _ _ =>
    letI := cm
    exact (ComonObj.comul (X := SortObject r B s) ▷ Word r B Γ) ≫ (α_ _ _ _).hom
  | comp _ _ hp hq => exact hp ≫ hq

/-- Assemble the actual tensor word using the comultiplication and counit
of a single testing stage. Entries are read at their literal positions. -/
noncomputable def probeWord {Z : r.Ambient} (cm : @Comonoid r.Ambient _ r.monoidal Z) :
    (Γ : List S.SortType) → (∀ i : (s : S.SortType) × Var Γ s, Z ⟶ SortObject r B i.1) →
      (Z ⟶ Word r B Γ)
  | [], _ => by
    letI := r.monoidal
    letI := cm
    exact ComonObj.counit
  | s :: Γ, x => by
    letI := r.monoidal
    letI := cm
    exact ComonObj.comul ≫ (x ⟨s, .here⟩ ⊗ₘ probeWord cm Γ (fun i => x ⟨i.1, .there i.2⟩))

/-- A chosen probing convention uses the original ordered tensor and its
quotient presentation. Its singleton reads the given unary identification. -/
structure ProbeChart (r : StructureRule.{u,v,w,t,h,d} S C O) (B : O)
    (tests : StructureInputPoints.{u,v,w,t,hp,dp,h,d} r) where
  stage (P : tests.Probe) : @Comonoid r.Ambient _ r.monoidal (tests.probe.obj P)
  symmetry : @SymmetricCategory r.Ambient _ r.monoidal
  commutative (P : tests.Probe) :
    letI := r.monoidal
    letI := symmetry
    letI := stage P
    Commutes (tests.probe.obj P)
  ordered (P : tests.Probe) (Γ : List S.SortType) (x : ActualPrimitivePredicate.Tuple tests B P Γ) :
    probeWord (r := r) (B := B) (stage P) Γ x ≫ orderedInputPresentation r Γ (r.carrier B) =
      ActualPrimitivePredicate.point tests B x
  unary (P : tests.Probe) (s : S.SortType) (x : ActualPrimitivePredicate.Tuple tests B P [s]) :
    ActualPrimitivePredicate.point tests B x ≫ (r.unaryIso s).hom.app (r.carrier B) = x ⟨s, .here⟩

/-- Copy, discard and permutation use the same structural convention on
the testing stage and the carrier. This certificate is required only by
the alternative that reads a syntactic occurrence using probes. -/
structure Coherent (F : Structure.{u,v,w,t,h,d,hp,dp} r B)
    (tests : StructureInputPoints.{u,v,w,t,hp,dp,h,d} r) extends ProbeChart r B tests where
  chosen : F.probe = some tests
  permutation (P : tests.Probe) (sym : @SymmetricCategory r.Ambient _ r.monoidal)
      (licensed : F.symmetry = some sym) :
    letI := r.monoidal
    letI := sym
    letI := stage P
    Commutes (tests.probe.obj P)
  copying (P : tests.Probe) (s : S.SortType) (cm : @Comonoid r.Ambient _ r.monoidal (SortObject r B s))
      (licensed : F.copying s = some cm) (x : tests.probe.obj P ⟶ SortObject r B s) :
    letI := r.monoidal
    letI := stage P
    letI := cm
    PreservesComonoid x

/-- The optional ordered probing convention imposes no copy or symmetry
on any carrier. The original ordered tensor constraint still applies. -/
def testing (tests : StructureInputPoints.{u,v,w,t,hp,dp,h,d} r) (B : O) :
    Structure.{u,v,w,t,h,d,hp,dp} r B := ⟨some tests, none, fun _ => none⟩

/-- A compatible ordered tuple chart supplies exactly the legacy fallback
at each selected node, with no additional structural licenses. -/
def ProbeChart.coherent {tests : StructureInputPoints.{u,v,w,t,hp,dp,h,d} r}
    (chart : ProbeChart r B tests) : Coherent (testing tests B) tests where
  toProbeChart := chart
  chosen := rfl
  permutation _ _ h := by cases h
  copying _ _ _ h := by cases h

/-- A twisted singleton coordinate precludes any compatible chart. -/
theorem no_chart_of_unary {tests : StructureInputPoints.{u,v,w,t,hp,dp,h,d} r}
    (P : tests.Probe) (s : S.SortType) (x : ActualPrimitivePredicate.Tuple tests B P [s])
    (twisted : ActualPrimitivePredicate.point tests B x ≫ (r.unaryIso s).hom.app (r.carrier B) ≠ x ⟨s, .here⟩) :
    ¬ Nonempty (ProbeChart r B tests) := fun ⟨chart⟩ => twisted (chart.unary P s x)

/-- An actual input map is the descent of the indicated circuit on the
ordered word. An already detecting interpretation of the written
renaming can instead be used at this occurrence. -/
inductive Reindex (F : Structure.{u,v,w,t,h,d,hp,dp} r B) : {Γ Δ : List S.SortType} →
    Renaming Δ Γ → (Input r B Γ ⟶ Input r B Δ) → Prop
  | circuit {Γ Δ} (p : Circuit F Γ Δ) (f : Input r B Γ ⟶ Input r B Δ)
      (ordered : orderedInputPresentation r Γ (r.carrier B) ≫ f =
        p.map ≫ orderedInputPresentation r Δ (r.carrier B)) : Reindex F (@p.positions) f
  | probed {Γ Δ} (t : StructureInputPoints.{u,v,w,t,hp,dp,h,d} r) (permitted : Coherent F t) (ρ : Renaming Δ Γ)
      (f : Input r B Γ ⟶ Input r B Δ) (h : ActualPrimitivePredicate.Reindexes t B (@ρ) f) :
      Reindex F (@ρ) f

/-- The empty circuit induces the identity on the interpreted input itself. -/
theorem Reindex.identity (F : Structure.{u,v,w,t,h,d,hp,dp} r B) (Γ : List S.SortType) :
    Reindex F (fun i : Var Γ _ => i) (𝟙 (Input r B Γ)) := by
  refine Reindex.circuit (F := F) (Circuit.identity Γ) (𝟙 _) ?_
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  simp

/-- The ordered epi makes an individual circuit's realization unique on
the presented input, including when the word is quotiented. -/
theorem circuit_unique {Γ Δ} (p : Circuit F Γ Δ) {f g : Input r B Γ ⟶ Input r B Δ}
    (hf : orderedInputPresentation r Γ (r.carrier B) ≫ f = p.map ≫ orderedInputPresentation r Δ (r.carrier B))
    (hg : orderedInputPresentation r Γ (r.carrier B) ≫ g = p.map ≫ orderedInputPresentation r Δ (r.carrier B)) :
    f = g := orderedInput_ext r Γ (r.carrier B) (hf.trans hg.symm)

/-- A one-output renaming records the exact occurrence read as a variable. -/
def singletonPosition {Γ : List S.SortType} {s : S.SortType} (i : Var Γ s) : Renaming [s] Γ
  | _, .here => i
  | _, .there j => nomatch j

/-- Read a single variable by a justified structural input map and the
rule's designated unary comparison. -/
def Position (F : Structure.{u,v,w,t,h,d,hp,dp} r B) {Γ : List S.SortType} {s : S.SortType}
    (i : Var Γ s) (f : Input r B Γ ⟶ SortObject r B s) : Prop :=
  ∃ g : Input r B Γ ⟶ Input r B [s], Reindex F (@singletonPosition _ _ _ i) g ∧
    g ≫ (r.unaryIso s).hom.app (r.carrier B) = f

/-- Split a concatenated input word at its literal list boundary. -/
noncomputable def splitWord (r : StructureRule.{u,v,w,t,h,d} S C O) (B : O)
    (Γ Δ : List S.SortType) : letI := r.monoidal; Word r B (Γ ++ Δ) ≅ Word r B Γ ⊗ Word r B Δ := by
  letI := r.monoidal
  induction Γ with
  | nil => exact (λ_ _).symm
  | cons s Γ ih => exact (Iso.refl (SortObject r B s) ⊗ᵢ ih) ≪≫ (α_ _ _ _).symm

/-- Replace one argument of a tensor word by a term on its contiguous
block of inputs, preserving every surrounding variable. -/
def slotSub {Γ : List S.SortType} {s : S.SortType} (t : Term S Γ s)
    (Δ : List S.SortType) : (Λ : List S.SortType) →
      Substitution S (Λ ++ s :: Δ) (Λ ++ (Γ ++ Δ))
  | [] => ⟨fun i => match i with
    | .here => t.rename (fun j => j.inLeft Δ)
    | .there j => .var (j.shift Γ)⟩
  | _ :: Λ => (slotSub t Δ Λ).lift

/-- Compute the same one-slot operation on the ordered ambient tensor.
The block uses its actual domain presentation before applying the term. -/
noncomputable def slotMap (r : StructureRule.{u,v,w,t,h,d} S C O) (B : O)
    {Γ : List S.SortType} {s : S.SortType} (f : Input r B Γ ⟶ SortObject r B s)
    (Δ : List S.SortType) : (Λ : List S.SortType) →
      (Word r B (Λ ++ (Γ ++ Δ)) ⟶ Word r B (Λ ++ s :: Δ))
  | [] => by
    letI := r.monoidal
    exact (splitWord r B Γ Δ).hom ≫ ((orderedInputPresentation r Γ (r.carrier B) ≫ f) ▷ Word r B Δ)
  | a :: Λ => by
    letI := r.monoidal
    exact SortObject r B a ◁ slotMap r B f Δ Λ

/-- A local Cartesian tuple chart can be used exactly when its displayed
coordinates really read the specified occurrences and separate arrows. -/
structure Coordinates (F : Structure.{u,v,w,t,h,d,hp,dp} r B) (Γ : List S.SortType) where
  project {s} (i : Var Γ s) : Input r B Γ ⟶ SortObject r B s
  position {s} (i : Var Γ s) : Position F i (project i)
  ext {Z : r.Ambient} {f g : Z ⟶ Input r B Γ} :
    (∀ {s} (i : Var Γ s), f ≫ project i = g ≫ project i) → f = g

/-- Extension by the value of this initializer on its actual domain. The
head and the retained tail have certified positions in the original context. -/
structure Extension (F : Structure.{u,v,w,t,h,d,hp,dp} r B) {Γ : List S.SortType} {a : S.SortType}
    {Z : r.Ambient} (x : Z ⟶ Input r B Γ) (v : Z ⟶ SortObject r B a) where
  head : Input r B (a :: Γ) ⟶ SortObject r B a
  headPosition : Position F (.here : Var (a :: Γ) a) head
  tail : Input r B (a :: Γ) ⟶ Input r B Γ
  tailPositions : Reindex F (fun i => Var.there i) tail
  ext {Y : r.Ambient} {f g : Y ⟶ Input r B (a :: Γ)} :
    f ≫ head = g ≫ head → f ≫ tail = g ≫ tail → f = g
  extend : Z ⟶ Input r B (a :: Γ)
  extend_head : extend ≫ head = v
  extend_tail : extend ≫ tail = x

/-- A total written term at this particular interpreted input. Inserting
an actual block of arguments tensors the known arrow in its original place,
including in monoidal modes with no Cartesian projections. -/
inductive Total (F : Structure.{u,v,w,t,h,d,hp,dp} r B) : {Γ : List S.SortType} → {s : S.SortType} →
    Term S Γ s → (Input r B Γ ⟶ SortObject r B s) → Prop
  | probed {Γ s} (tests : StructureInputPoints.{u,v,w,t,hp,dp,h,d} r) (allowed : Coherent F tests)
      (e : Term S Γ s) {f} (value : ProgramTerm.Represents tests B e f) : Total F e f
  | total (j : S.Total) : Total F (Term.primitive (.total j)) (r.total B j)
  | quantity (j : S.Quantity) : Total F (Term.primitive (.quantity j)) (r.quantity B j)
  | var {Γ s} (i : Var Γ s) {f} (pos : Position F i f) : Total F (.var i) f
  | rename {Γ Δ s} (e : Term S Δ s) {f} (body : Total F e f)
      (ρ : Renaming Δ Γ) {g} (wire : Reindex F (@ρ) g) : Total F (e.rename ρ) (g ≫ f)
  | slot {Γ Δ Λ s a} (body : Term S (Λ ++ a :: Δ) s) {f} (hb : Total F body f)
      (init : Term S Γ a) {v} (hi : Total F init v)
      (g : Input r B (Λ ++ (Γ ++ Δ)) ⟶ Input r B (Λ ++ a :: Δ))
      (descends : orderedInputPresentation r _ (r.carrier B) ≫ g =
        slotMap r B v Δ Λ ≫ orderedInputPresentation r _ (r.carrier B)) :
      Total F (body.substitute (slotSub init Δ Λ)) (g ≫ f)
  | substitute {Γ Δ s} (body : Term S Δ s) {f} (hb : Total F body f)
      (θ : Substitution S Δ Γ) (c : Coordinates F Δ) (g : Input r B Γ ⟶ Input r B Δ)
      (args : ∀ {a} (i : Var Δ a), Total F (θ i) (g ≫ c.project i)) :
      Total F (body.substitute θ) (g ≫ f)
  | letBind {Γ a s} (init : Term S Γ a) (body : Term S (a :: Γ) s) {v f}
      (hi : Total F init v) (hb : Total F body f) (extension : Extension F (𝟙 (Input r B Γ)) v) :
      Total F (.letBind init body) (extension.extend ≫ f)

/-- A substitution on this occurrence can use structural routing, insertion
of a term in a tensor block, or a tuple with certified coordinates. -/
inductive Substitutes (F : Structure.{u,v,w,t,h,d,hp,dp} r B) : {Γ Δ : List S.SortType} →
    Substitution S Δ Γ → (Input r B Γ ⟶ Input r B Δ) → Prop
  | tuple {Γ Δ} (θ : Substitution S Δ Γ) (c : Coordinates F Δ) (g : Input r B Γ ⟶ Input r B Δ)
      (args : ∀ {a} (i : Var Δ a), Total F (θ i) (g ≫ c.project i)) : Substitutes F θ g
  | slot {Γ s} (e : Term S Γ s) {v} (value : Total F e v) (Δ Λ : List S.SortType)
      (g : Input r B (Λ ++ (Γ ++ Δ)) ⟶ Input r B (Λ ++ s :: Δ))
      (descends : orderedInputPresentation r _ (r.carrier B) ≫ g =
        slotMap r B v Δ Λ ≫ orderedInputPresentation r _ (r.carrier B)) :
      Substitutes F (slotSub e Δ Λ) g

/-- The whole ambient graph of a partial program. Substitution and strict
binding compute the value from the other leg of the actual pullback. -/
inductive Guarded (F : Structure.{u,v,w,t,h,d,hp,dp} r B) : {Γ : List S.SortType} → {s : S.SortType} →
    Term S Γ s → (m : MonoOver (Input r B Γ)) → ((m : r.Ambient) ⟶ SortObject r B s) → Prop
  | probed {Γ s} (tests : StructureInputPoints.{u,v,w,t,hp,dp,h,d} r) (allowed : Coherent F tests)
      (e : Term S Γ s) {m f} (value : ProgramTerm.GenuineGuarded tests B e m f) : Guarded F e m f
  | primitive (p : S.Partial) : Guarded F (Term.primitive (.partialOp p)) (r.domain B p) (r.partialValue B p)
  | total {Γ s} (e : Term S Γ s) {f} (value : Total F e f) (m : MonoOver (Input r B Γ))
      (full : IsIso m.arrow) : Guarded F e m (m.arrow ≫ f)
  | rename {Γ Δ s} (e : Term S Δ s) {m v} (body : Guarded F e m v)
      (ρ : Renaming Δ Γ) {g} (wire : Reindex F (@ρ) g)
      (n : MonoOver (Input r B Γ)) (k : (n : r.Ambient) ⟶ (m : r.Ambient))
      (pb : IsPullback n.arrow k g m.arrow) : Guarded F (e.rename ρ) n (k ≫ v)
  | substitute {Γ Δ s} (e : Term S Δ s) {m v} (body : Guarded F e m v)
      (θ : Substitution S Δ Γ) {g} (args : Substitutes F θ g)
      (n : MonoOver (Input r B Γ)) (k : (n : r.Ambient) ⟶ (m : r.Ambient))
      (pb : IsPullback n.arrow k g m.arrow) : Guarded F (e.substitute θ) n (k ≫ v)
  | letBind {Γ a s} (init : Term S Γ a) (body : Term S (a :: Γ) s) {m v m' v'}
      (hi : Guarded F init m v) (hb : Guarded F body m' v') (e : Extension F m.arrow v)
      (n : MonoOver (Input r B Γ)) (first : (n : r.Ambient) ⟶ (m : r.Ambient))
      (second : (n : r.Ambient) ⟶ (m' : r.Ambient)) (hn : first ≫ m.arrow = n.arrow)
      (pb : IsPullback first second e.extend m'.arrow) : Guarded F (.letBind init body) n (second ≫ v')

open ActualPrimitivePredicate in
/-- The positive atom at exactly its written variable positions, tested
over every ambient object on both sides of the asserted locus. -/
def Atom (F : Structure.{u,v,w,t,h,d,hp,dp} r B) {Γ} (a : Atomic S Γ) (p : MonoOver (Input r B Γ)) : Prop :=
  match a with
  | .eq i j => ∃ f g, Position F i f ∧ Position F j g ∧
      ∀ (Z : r.Ambient) (z : Z ⟶ Input r B Γ), Factors z p ↔ z ≫ f = z ≫ g
  | .rel s vars => ∃ g, Reindex F (@vars) g ∧ InverseImage g (r.relation B s) p
  | .domain s vars => ∃ g, Reindex F (@vars) g ∧ InverseImage g (r.domain B s) p
  | .graph op vars y => ∃ f g, Reindex F (@vars) f ∧ Position F y g ∧
      ∀ (Z : r.Ambient) (z : Z ⟶ Input r B Γ), Factors z p ↔ operation B op (z ≫ f) (z ≫ g)

open ActualPrimitivePredicate in
/-- A written positive formula evaluated by its primitive subobjects and
the factorization order of actual monos at the particular occurrence. -/
inductive Predicate (F : Structure.{u,v,w,t,h,d,hp,dp} r B) : {Γ : List S.SortType} →
    Formula S Γ → MonoOver (Input r B Γ) → Prop
  | probed {Γ} (tests : StructureInputPoints.{u,v,w,t,hp,dp,h,d} r) (allowed : Coherent F tests)
      (φ : Formula S Γ) {m} (value : Denotes tests B φ m) : Predicate F φ m
  | namedRelation (s : S.Rel) : Predicate F (.atom (.rel s (fun i => i))) (r.relation B s)
  | namedDomain (p : S.Partial) : Predicate F (.atom (.domain p (fun i => i))) (r.domain B p)
  | atom {Γ} (a : Atomic S Γ) {p} (value : Atom F a p) : Predicate F (.atom a) p
  | truth {Γ} {p : MonoOver (Input r B Γ)} (greatest : ∀ q, Below q p) : Predicate F .truth p
  | falsehood {Γ} {p : MonoOver (Input r B Γ)} (least : ∀ q, Below p q) : Predicate F .falsehood p
  | conj {Γ} {φ ψ : Formula S Γ} {p q m} (left : Predicate F φ p) (right : Predicate F ψ q)
      (first : Below m p) (second : Below m q) (greatest : ∀ n, Below n p → Below n q → Below n m) :
      Predicate F (.conj φ ψ) m
  | disj {Γ} {φ ψ : Formula S Γ} {p q m} (left : Predicate F φ p) (right : Predicate F ψ q)
      (first : Below p m) (second : Below q m) (least : ∀ n, Below p n → Below q n → Below m n) :
      Predicate F (.disj φ ψ) m
  | ex {Γ s} {φ : Formula S (s :: Γ)} {p q} (body : Predicate F φ p)
      (g : Input r B (s :: Γ) ⟶ Input r B Γ) (tail : Reindex F (fun i => Var.there i) g)
      (image : ∀ n, Below q n ↔ Factors (p.arrow ≫ g) n) : Predicate F (.ex φ) q

end Intrinsic

variable {S T : Theory.{u}} {C : Cat.{v,w}} {O : Type t}

/-- The five actual typed meanings required by a single written translation.
The structural convention can be empty even if the ambient mode has no
jointly detecting tuple probes. -/
structure IntrinsicProgramRealization (r : StructureRule.{u,v,w,t,h,d} T.signature C O)
    (i : Interpretation S T) (B : O) where
  structural : Intrinsic.Structure.{u,v,w,t,h,d,hp,dp} r B
  total (f : S.signature.Total) : {g // Intrinsic.Total structural (i.translation.operation (.total f)) g}
  relation (s : S.signature.Rel) : {m // Intrinsic.Predicate structural (i.translation.relation s) m}
  domain (p : S.signature.Partial) : {m // Intrinsic.Predicate structural (i.translation.partialDomain p) m}
  partialValue (p : S.signature.Partial) :
    {g // Intrinsic.Guarded structural (i.translation.operation (.partialOp p)) (domain p).val g}
  quantity (q : S.signature.Quantity) : {g // Intrinsic.Total structural (i.translation.operation (.quantity q)) g}

variable {r : StructureRule.{u,v,w,t,h,d} T.signature C O} {i : Interpretation S T}
variable {B : O} {tests : StructureInputPoints.{u,v,w,t,hp,dp,h,d} r}

/-- Keep the five existing ambient maps and monos of a coherent probing
convention. Its compatibility with the original input word is explicit. -/
def IntrinsicProgramRealization.ofProbed (old : ProgramRealization i tests B)
    (chart : Intrinsic.ProbeChart r B tests) : IntrinsicProgramRealization r i B where
  structural := Intrinsic.testing tests B
  total f := ⟨(old.total f).val, .probed tests chart.coherent _ (old.total f).property⟩
  relation s := ⟨(old.relation s).val, .probed tests chart.coherent _ (old.relation s).property⟩
  domain p := ⟨(old.domain p).val, .probed tests chart.coherent _ (old.domain p).property⟩
  partialValue p := ⟨(old.partialValue p).val, .probed tests chart.coherent _ (old.partialValue p).property⟩
  quantity q := ⟨(old.quantity q).val, .probed tests chart.coherent _ (old.quantity q).property⟩

/-- An interpretation with no source primitives has a realization on
every target model, including those with no tuple probes. -/
def IntrinsicProgramRealization.ofEmpty (r : StructureRule.{u,v,w,t,h,d} T.signature C O)
    (i : Interpretation S T) (B : O) [IsEmpty S.signature.Total] [IsEmpty S.signature.Rel]
    [IsEmpty S.signature.Partial] [IsEmpty S.signature.Quantity] :
    IntrinsicProgramRealization.{u,v,w,t,h,d,hp,dp} r i B where
  structural := Intrinsic.ordered r B
  total f := isEmptyElim f
  relation s := isEmptyElim s
  domain p := isEmptyElim p
  partialValue p := isEmptyElim p
  quantity q := isEmptyElim q

end SHIGURE.SemanticChanges.CanonicalPrimitive
