import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Primitive records for Definition 8.1

The comma category keeps raw endpoint structures and a carrier arrow before
either endpoint has passed its theory's Laws. Its core compares arrows by
invertible commuting squares. A contravariant family over these squares
records a chosen translation, fixed data and witnesses. Its Grothendieck
construction retains the comparison of the chosen data, including its
transport isomorphisms. The separate Law and preservation tests can therefore
also be evaluated on unsuccessful or never-generated outputs.
-/

open CategoryTheory
open SHIGURE.SemanticChanges

universe k l d hk hl hd j hj m hm

namespace SHIGURE.ConstrainedChanges.PrimitiveRecords

variable {K : Type k} {L : Type l} {D : Type d}
  [Category.{hk} K] [Category.{hl} L] [Category.{hd} D]

/-- Raw structures at either end and the state map between their carriers. -/
abbrev Base (U : K ⥤ D) (V : L ⥤ D) := Core (Comma U V)

variable {U : K ⥤ D} {V : L ⥤ D}

/-- The fiber describes the chosen syntax, fixed data and witnesses at a raw arrow. -/
abbrev Decorations (U : K ⥤ D) (V : L ⥤ D) :=
  Pseudofunctor (LocallyDiscrete (Base U V)ᵒᵖ) Cat.{hj,j}

/-- All decorated raw records, with invertible comparisons over endpoint squares. -/
abbrev Raw (J : Decorations U V) := Core (Pseudofunctor.CoGrothendieck J)

/-- Assemble a raw record before evaluating any Law or preservation condition. -/
def record (J : Decorations U V) (x : Base U V) (w : J.obj ⟨Opposite.op x⟩) : Raw J :=
  ⟨⟨x, w⟩⟩

variable (J : Decorations U V)

/-- The state and endpoint data of every record and of every comparison. -/
def rawBase : Raw J ⥤ Base U V :=
  Core.inclusion _ ⋙ Pseudofunctor.CoGrothendieck.forget J

/-- The source endpoint with its full primitive structure. -/
def left : Raw J ⥤ K := rawBase J ⋙ Core.inclusion _ ⋙ Comma.fst U V

/-- The target endpoint with its full primitive structure. -/
def right : Raw J ⥤ L := rawBase J ⋙ Core.inclusion _ ⋙ Comma.snd U V

/-- The original state map, before and after evaluation of the independent conditions. -/
def state (x : Raw J) : U.obj ((left J).obj x) ⟶ V.obj ((right J).obj x) := x.of.base.of.hom

/-- Both endpoint components of an actual comparison commute with the recorded state. -/
theorem square {x y : Raw J} (g : x ⟶ y) :
    U.map ((left J).map g) ≫ state J y = state J x ≫ V.map ((right J).map g) :=
  g.iso.hom.base.iso.hom.w

/-- Comparison of the original chosen data, in the fiber of their transported endpoints. -/
def decorationComparison {x y : Raw J} (g : x ⟶ y) :
    x.of.fiber ⟶ (J.map g.iso.hom.base.op.toLoc).toFunctor.obj y.of.fiber :=
  g.iso.hom.fiber

/-- The independent tests used to assemble the output predicate in Definition 8.1. -/
structure Tests where
  /-- Evaluation of the written Laws at the source structure. -/
  srcLaw : K → Prop
  /-- Evaluation of the written Laws at the target structure. -/
  tgtLaw : L → Prop
  /-- The primitive preservation equations for this record's map and translation. -/
  preserves : Raw J → Prop
  /-- Additional conditions on this record and its chosen data. -/
  extra : Raw J → Prop

variable {J} (P : Tests J)

/-- Independent semantic membership, also defined for records outside the generated image. -/
def Q : ObjectProperty (Raw J) := fun x =>
  P.srcLaw ((left J).obj x) ∧ P.tgtLaw ((right J).obj x) ∧ P.preserves x ∧ P.extra x

/-- Recover both endpoint Law evaluations, primitive preservation and the extra test. -/
theorem mem_iff (x : Raw J) : Q P x ↔
    P.srcLaw ((left J).obj x) ∧ P.tgtLaw ((right J).obj x) ∧ P.preserves x ∧ P.extra x :=
  Iff.rfl

/-- Admissible output records retain all the original comparisons. -/
abbrev Adm := (Q P).FullSubcategory

/-- Transport each independent test along its own comparisons before taking their conjunction. -/
theorem q_invariant
    (src : ∀ {a b : K}, (a ≅ b) → (P.srcLaw a ↔ P.srcLaw b))
    (tgt : ∀ {a b : L}, (a ≅ b) → (P.tgtLaw a ↔ P.tgtLaw b))
    (keep : ∀ {x y : Raw J}, (x ⟶ y) → (P.preserves x ↔ P.preserves y))
    (extra : ∀ {x y : Raw J}, (x ⟶ y) → (P.extra x ↔ P.extra y))
    {x y : Raw J} (g : x ⟶ y) : Q P x ↔ Q P y :=
  and_congr (src ((left J).mapIso (asIso g)))
    (and_congr (tgt ((right J).mapIso (asIso g))) (and_congr (keep g) (extra g)))

variable {M : Type m} [Category.{hm} M]

/-- Primitive readouts of lawful endpoints, compared to the original displayed carriers. -/
structure LawfulEndpoints (F : M ⥤ D) where
  /-- Realize the lawful source and its primitive comparisons. -/
  src : Adm P ⥤ M
  /-- Realize the lawful target and its primitive comparisons. -/
  tgt : Adm P ⥤ M
  /-- The displayed source is the carrier of the original raw source. -/
  srcCarrier : src ⋙ F ≅ (Q P).ι ⋙ left J ⋙ U
  /-- The displayed target is the carrier of the original raw target. -/
  tgtCarrier : tgt ⋙ F ≅ (Q P).ι ⋙ right J ⋙ V

variable {P} {F : M ⥤ D} (E : LawfulEndpoints P F)

/-- The carrier-level natural transformation from the original raw squares. -/
def carrierState : E.src ⋙ F ⟶ E.tgt ⋙ F :=
  E.srcCarrier.hom ≫
    ({ app := fun x => state J x.obj
       naturality := fun _ _ g => square J g.hom } :
      (Q P).ι ⋙ left J ⋙ U ⟶ (Q P).ι ⋙ right J ⋙ V) ≫ E.tgtCarrier.inv

variable (h : ∀ x : Adm P, E.src.obj x ⟶ E.tgt.obj x)
  (display : ∀ x, F.map (h x) = (carrierState E).app x)

/-- Primitive preservation produces each lawful state arrow. Faithfulness of
its carrier display and the original raw square then give naturality. -/
def actualArrows (display : ∀ x, F.map (h x) = (carrierState E).app x) [F.Faithful] : Adm P ⥤ Arrow M where
  obj x := Arrow.mk (h x)
  map {x y} g := Arrow.homMk (E.src.map g) (E.tgt.map g) (by
    change E.src.map g ≫ h y = h x ≫ E.tgt.map g
    apply F.map_injective
    rw [Functor.map_comp, Functor.map_comp, display y, display x]
    exact (carrierState E).naturality g)
  map_id x := by apply Arrow.hom_ext <;> simp
  map_comp f g := by apply Arrow.hom_ext <;> simp

/-- Forget decoration and retain the actual lawful arrow and both endpoint comparisons. -/
noncomputable def realChangeFunctor [F.Faithful] : Adm P ⥤ ChangeGroupoid M where
  obj x := ⟨(actualArrows E h display).obj x⟩
  map g := by
    letI : IsIso ((Q P).ι.map g) := inferInstanceAs (IsIso g.hom)
    letI : IsIso g := isIso_of_reflects_iso g (Q P).ι
    exact ⟨(actualArrows E h display).mapIso (asIso g)⟩
  map_id x := by
    apply Core.hom_ext
    exact (actualArrows E h display).map_id x
  map_comp f g := by
    apply Core.hom_ext
    exact (actualArrows E h display).map_comp f g

/-- The extracted arrow has the carrier map of the independently admitted record. -/
theorem realChangeFunctor_state [F.Faithful] (x : Adm P) :
    F.map (((realChangeFunctor E h display).obj x).of.hom) = (carrierState E).app x :=
  display x

/-- Forgetting chosen data retains the source component of the original comparison. -/
theorem realChangeFunctor_map_left [F.Faithful] {x y : Adm P} (g : x ⟶ y) :
    ((realChangeFunctor E h display).map g).iso.hom.left = E.src.map g := rfl

/-- Forgetting chosen data retains the target component of the original comparison. -/
theorem realChangeFunctor_map_right [F.Faithful] {x y : Adm P} (g : x ⟶ y) :
    ((realChangeFunctor E h display).map g).iso.hom.right = E.tgt.map g := rfl

end SHIGURE.ConstrainedChanges.PrimitiveRecords
