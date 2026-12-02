import Formal.SHIGURE.Part3.SemanticChanges.ActualPrimitivePredicates
import Formal.SHIGURE.Part3.SemanticChanges.OrderedPrimitiveInputs
import Mathlib.CategoryTheory.Monoidal.Comon_

/-!
# Structural maps on ordered input words

Each permitted permutation, deletion and copy gives a map of ordered
tensor words and a renaming of the corresponding variable positions.
An epimorphic presentation determines the descent of a fixed word map.
The optional tuple charts describe these maps on the chosen probe stages.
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
the testing stage and the carrier. The compatibility concerns maps
from the specified testing stages. -/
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

/-- An ordered chart supplies the listed equations for the testing stages. -/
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
ordered word. The probe constructor records its action
on the specified tuples. -/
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

/-- The projections of a tuple chart realize its positions and distinguish maps. -/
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

end Intrinsic

end SHIGURE.SemanticChanges.CanonicalPrimitive
