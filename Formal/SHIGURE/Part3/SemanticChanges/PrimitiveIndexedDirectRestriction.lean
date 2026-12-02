import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveDirectRestriction
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveIndexedTransport

/-!
# Restricting raw carrier symbols over moving theories

The carrier image consists of independent raw families that occur on actual
model arrows. At a fixed interpretation, identifying that image with the
six written equations is a separate classification. Here it is stable under
direct projection and under the dependent carrier action of a coefficient
change. Both actions induce functors on comparisons with moving theories.

## Implementation notes

Faithfulness comes from representing model morphisms by their carrier
components. An occurrence witness proves that the result belongs to the
image; it does not supply the value of a restricted symbol. The coefficient
action is needed only on carrier maps between actual endpoint models.
-/

open CategoryTheory
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe j b t u v w w' z m n

noncomputable section

namespace SHIGURE.SemanticChanges.PrimitiveIndexedDirectRestriction

open PrimitiveDirectRestriction

variable {J : Type j} [Category.{b} J]
variable {F G N : TheorySemantics.{j,b,t,max u v} J}
variable {C : Cat.{v,w}} {C' : Cat.{v,w'}}

/-- The model-level carrier diagrams of Setting 7.1, before imposing a
presentation of the admitted carrier families. -/
structure Carriers (C : Cat.{v,w}) (F : TheorySemantics.{j,b,t,max u v} J) where
  /-- The actual sort names of each theory. -/
  SortName : J → Type u
  /-- Forget everything except the carriers and the maps on those carriers. -/
  read (i : J) : theoryFiber F i ⥤ (SortName i → C)
  /-- Morphisms of models are determined by all their sort components. -/
  faithful (i : J) : (read i).Faithful
  /-- The sort function of the selected interpretation. -/
  sort {i k : J} (f : i ⟶ k) : SortName i → SortName k
  /-- The pullback of a model and of every relevant model arrow reindexes
  its carrier by the interpretation sort function. -/
  pull {i k : J} (f : i ⟶ k) :
    theoryRestriction F f ⋙ read i ≅ read k ⋙ select C (sort f)

/-- Strict model carrier identifications and their map law give the
indexed carrier diagram. A non-strict display can instead compose the
model pullback comparison with these coordinates. -/
def Carriers.ofRetains (names : J → Type u) (read : ∀ i, theoryFiber F i ⥤ (names i → C))
    (faithful : ∀ i, (read i).Faithful)
    (sort : ∀ {i k : J}, (i ⟶ k) → names i → names k)
    (pull : ∀ {i k : J} (f : i ⟶ k),
      Retains (read k) (read i) (theoryRestriction F f) (sort f)) :
    Carriers.{j,b,t,u,v,w} C F where
  SortName := names
  read := read
  faithful := faithful
  sort := sort
  pull f := (pull f).coordinates

attribute [local instance] Carriers.faithful

variable (D : Carriers.{j,b,t,u,v,w} C F)

/-- A raw family with independent endpoints in the theory fibers. -/
abbrev Family {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k) :=
  (D.read i).obj A ⟶ (D.read k ⋙ select C (D.sort f)).obj B

/-- The actual carrier family of a state map in the specified pullback coordinates. -/
def values {i k : J} (f : i ⟶ k) {A : theoryFiber F i} {B : theoryFiber F k}
    (g : A ⟶ (theoryRestriction F f).obj B) : Family D f A B :=
  (D.read i).map g ≫ (D.pull f).hom.app B

/-- Full carrier coordinates distinguish arbitrary state maps. -/
theorem values_injective {i k : J} (f : i ⟶ k) {A : theoryFiber F i} {B : theoryFiber F k} :
    Function.Injective (values D f (A := A) (B := B)) := by
  intro g h same
  apply (D.read i).map_injective
  exact (cancel_mono ((D.pull f).hom.app B)).mp same

/-- The semantic image of the actual model arrows in the independent
product of carrier Hom types. -/
abbrev Image {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k) :=
  {H : Family D f A B // ∃ g : A ⟶ (theoryRestriction F f).obj B, values D f g = H}

/-- Actual theory-changing arrows are classified by their carrier image.
The choice of an occurrence witness is immaterial by faithfulness. -/
def mode : PrimitiveTheoryMode F where
  Symbols := Image D
  evaluate _ _ _ H := H.property.choose
  recover f _ _ g := ⟨values D f g, g, rfl⟩
  evaluate_recover f _ _ g := values_injective D f (Exists.choose_spec
    (show ∃ h, values D f h = values D f g from ⟨g, rfl⟩))
  recover_evaluate _ _ _ H := Subtype.ext H.property.choose_spec

/-- The represented arrow of a carrier-image object has its supplied raw
components. This gives the witness used to prove closure of the image. -/
theorem values_evaluate {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k)
    (H : Image D f A B) : values D f ((mode D).evaluate f A B H) = H.val :=
  H.property.choose_spec

variable {D}

/-- The endpoint functor induced by a context or coefficient transformation. -/
abbrev app {F G : TheorySemantics.{j,b,t,z} J} (α : F ⟶ G) (i : J) := (α.app (.mk (Opposite.op i))).toFunctor

/-- The original model-level comparison interchanges the two endpoint
functors with the actual theory pullback. -/
abbrev interchange {F G : TheorySemantics.{j,b,t,z} J} (α : F ⟶ G) {i k : J} (f : i ⟶ k) :
    theoryRestriction F f ⋙ app α i ≅ app α k ⋙ theoryRestriction G f :=
  Cat.Hom.toNatIso (α.naturality f.op.toLoc)

/-- The model-level laws for a supported context inclusion. The target
carrier diagram uses the translated sort names on both sides. -/
structure Context (D : Carriers.{j,b,t,u,v,w} C F) (U : Carriers.{j,b,t,u,v,w} C G)
    (α : F ⟶ G) where
  /-- The actual inclusion of sort names in each theory. -/
  includeSort (i : J) : U.SortName i ↪ D.SortName i
  /-- Retaining the source sort retains the translated target sort. -/
  sort_comm {i k : J} (f : i ⟶ k) (s : U.SortName i) :
    includeSort k (U.sort f s) = D.sort f (includeSort i s)

  /-- The actual endpoint functor restricts every carrier of every model map. -/
  retains (i : J) : Retains (D.read i) (U.read i) (app α i) (includeSort i)
  /-- The actual model-level interchange leaves retained carriers unchanged
  in the specified coordinates. -/
  compatible {i k : J} (f : i ⟶ k) : Compatible (retains i)
    ((retains k).translated (D.sort f) (U.sort f) (sort_comm f))
    (D.pull f) (U.pull f) (interchange α f)

variable {U : Carriers.{j,b,t,u,v,w} C G} {α : F ⟶ G}

/-- Direct action on carrier-image objects. Only the proof of membership
uses the semantic map; the symbol itself is read from the retained index. -/
def Context.symbols (d : Context D U α) {i k : J} (f : i ⟶ k)
    (A : theoryFiber F i) (B : theoryFiber F k) (H : Image D f A B) :
    Image U f ((app α i).obj A) ((app α k).obj B) := by
  let H₀ : Comma (D.read i) (D.read k ⋙ select C (D.sort f)) := ⟨A, B, H.val⟩
  let q := d.retains i
  let r := (d.retains k).translated (D.sort f) (U.sort f) (d.sort_comm f)
  refine ⟨((restrictRaw q r).obj H₀).hom, ?_⟩
  obtain ⟨g, hg⟩ := H.property
  exact ⟨(app α i).map g ≫ (interchange α f).hom.app B,
    represents_restrict q r _ _ _ (d.compatible f) H₀ g hg⟩

/-- Formula for every symbol in the actual indexed context restriction. -/
theorem Context.symbol_component (d : Context D U α) {i k : J} (f : i ⟶ k)
    (A : theoryFiber F i) (B : theoryFiber F k) (H : Image D f A B) (s : U.SortName i) :
    (d.symbols f A B H).val s =
      eqToHom ((d.retains i).carrier A s) ≫ H.val (d.includeSort i s) ≫
        eqToHom ((((d.retains k).translated (D.sort f) (U.sort f) (d.sort_comm f)).carrier B s).symm) :=
  rfl

/-- All the directly retained symbols agree with the actual state map
through the original model-level interchange. -/
theorem Context.symbols_eq_transport (d : Context D U α) {i k : J} (f : i ⟶ k)
    (A : theoryFiber F i) (B : theoryFiber F k) (H : Image D f A B) :
    d.symbols f A B H = (mode D).transportSymbols (mode U) α f A B H := by
  apply Subtype.ext
  exact (represents_restrict (d.retains i)
    ((d.retains k).translated (D.sort f) (U.sort f) (d.sort_comm f))
    _ _ _ (d.compatible f) ⟨A, B, H.val⟩ ((mode D).evaluate f A B H)
    (values_evaluate D f A B H)).symm

/-- Setting 7.1's action of a coefficient functor on a single permitted
carrier map. No extension to a functor on the ambient categories is needed. -/
structure Coefficient (D : Carriers.{j,b,t,u,v,w} C F)
    (V : Carriers.{j,b,t,u,v,w'} C' G) (α : F ⟶ G) where
  /-- Coefficient change preserves each sort name. The function accommodates
  different Lean representations for the same names. -/
  names (i : J) : V.SortName i ≃ D.SortName i
  /-- Act on the carrier Hom of the specified pair of actual models. -/
  onHom {i : J} (A A' : theoryFiber F i) (s : V.SortName i) :
    ((D.read i).obj A (names i s) ⟶ (D.read i).obj A' (names i s)) →
      ((V.read i).obj ((app α i).obj A) s ⟶ (V.read i).obj ((app α i).obj A') s)
  /-- The coefficient functor has these components on every actual model arrow. -/
  map_carrier {i : J} {A A' : theoryFiber F i} (g : A ⟶ A') (s : V.SortName i) :
    onHom A A' s ((D.read i).map g (names i s)) =
      (V.read i).map ((app α i).map g) s

variable {V : Carriers.{j,b,t,u,v,w'} C' G}

/-- Apply coefficient change to independent symbols, with both actual
pullback identifications and the model-level interchange at the target. -/
def Coefficient.raw (d : Coefficient D V α) {i k : J} (f : i ⟶ k)
    (A : theoryFiber F i) (B : theoryFiber F k) (H : Family D f A B) :
    Family V f ((app α i).obj A) ((app α k).obj B) :=
  (fun s => d.onHom A ((theoryRestriction F f).obj B) s
    ((H ≫ (D.pull f).inv.app B) (d.names i s))) ≫
    (V.read i).map ((interchange α f).hom.app B) ≫ (V.pull f).hom.app _

/-- For arbitrary actual state maps, the independent coefficient action
reads off the model map followed by the specified interchange. -/
theorem Coefficient.raw_values (d : Coefficient D V α) {i k : J} (f : i ⟶ k)
    (A : theoryFiber F i) (B : theoryFiber F k) (g : A ⟶ (theoryRestriction F f).obj B) :
    d.raw f A B (values D f g) =
      values V f ((app α i).map g ≫ (interchange α f).hom.app B) := by
  have point : (fun s => d.onHom A ((theoryRestriction F f).obj B) s
      ((D.read i).map g (d.names i s))) = (V.read i).map ((app α i).map g) :=
    funext (d.map_carrier g)
  have unpull : values D f g ≫ (D.pull f).inv.app B = (D.read i).map g :=
    (Iso.comp_inv_eq ((D.pull f).app B)).mpr rfl
  unfold Coefficient.raw
  rw [unpull, point]
  simp only [values, Functor.map_comp, Category.assoc]

/-- The directly changed symbols belong to the carrier image. -/
def Coefficient.symbols (d : Coefficient D V α) {i k : J} (f : i ⟶ k)
    (A : theoryFiber F i) (B : theoryFiber F k) (H : Image D f A B) :
    Image V f ((app α i).obj A) ((app α k).obj B) := by
  refine ⟨d.raw f A B H.val, ?_⟩
  obtain ⟨g, hg⟩ := H.property
  exact ⟨_, (d.raw_values f A B g).symm.trans (congrArg (d.raw f A B) hg)⟩

/-- Every directly changed carrier image equals the carrier image of the
model transformation, including its full interchange map. -/
theorem Coefficient.symbols_eq_transport (d : Coefficient D V α) {i k : J} (f : i ⟶ k)
    (A : theoryFiber F i) (B : theoryFiber F k) (H : Image D f A B) :
    d.symbols f A B H = (mode D).transportSymbols (mode V) α f A B H := by
  apply Subtype.ext
  exact (congrArg (d.raw f A B) (values_evaluate D f A B H).symm).trans
    (d.raw_values f A B ((mode D).evaluate f A B H))

/-- Replace the object formula of an indexed model transport by its
independently computed value. Equalities here are proved separately for
each action from its model-level component laws. -/
def withSymbols {F G : TheorySemantics.{j,b,t,z} J} {A : PrimitiveTheoryMode F} {B : PrimitiveTheoryMode G}
    (α : F ⟶ G)
    (p : ∀ {i k : J} (f : i ⟶ k) (X : theoryFiber F i) (Y : theoryFiber F k),
      A.Symbols f X Y → B.Symbols f ((app α i).obj X) ((app α k).obj Y))
    (calculation : ∀ {i k : J} (f : i ⟶ k) (X : theoryFiber F i) (Y : theoryFiber F k)
      (H : A.Symbols f X Y), p f X Y H = A.transportSymbols B α f X Y H) :
    A.Comparisons ⥤ B.Comparisons :=
  (A.transport B α).copyObj (fun x =>
    ⟨(Pseudofunctor.CoGrothendieck.map α).obj x.source,
      (Pseudofunctor.CoGrothendieck.map α).obj x.target, x.interpretation,
      p x.interpretation x.source.fiber x.target.fiber x.symbols⟩) (fun x =>
    eqToIso ((A.transport_obj B α x).trans (congrArg (PrimitiveTheoryMode.Object.mk _ _ _)
      (calculation x.interpretation _ _ x.symbols).symm)))

/-- A copied functor with pointwise equal object values also agrees on all
maps, including squares between different source and target theories. -/
theorem copied_eq {A B : Type*} [Category* A] [Category* B] (f : A ⥤ B)
    (p : A → B) (h : ∀ x, f.obj x = p x) :
    f.copyObj p (fun x => eqToIso (h x)) = f := by
  have e := (funext h).symm
  subst p
  apply Functor.ext_of_iso (f.isoCopyObj _ (fun x => eqToIso (h x))).symm (fun _ => rfl)

/-- The indexed context restriction acts on objects by literal projection
and on all moving-theory comparison squares by the actual model transport. -/
def Context.functor (d : Context D U α) :
    (mode D).Comparisons ⥤ (mode U).Comparisons :=
  withSymbols α d.symbols d.symbols_eq_transport

/-- The indexed direct restriction and the model-level action agree as
functors, so the identity includes every endpoint and theory comparison. -/
theorem Context.functor_eq (d : Context D U α) :
    d.functor = (mode D).transport (mode U) α := copied_eq _ _ _

/-- The coefficient functor acts by the independently specified dependent
carrier action and by the original interchange on each interpretation. -/
def Coefficient.functor (d : Coefficient D V α) :
    (mode D).Comparisons ⥤ (mode V).Comparisons :=
  withSymbols α d.symbols d.symbols_eq_transport

/-- Comparison squares of the directly coefficient-changed objects are
transported by the same model transformation as their state maps. -/
theorem Coefficient.functor_eq (d : Coefficient D V α) :
    d.functor = (mode D).transport (mode V) α := copied_eq _ _ _

/-- The direct restriction commutes with evaluation as a natural
isomorphism on the entire groupoid with moving theories. -/
def Context.readout (d : Context D U α) :
    d.functor ⋙ (mode U).readout ≅ (mode D).readout ⋙
      mapChanges (Pseudofunctor.CoGrothendieck.map α) :=
  eqToIso (congrArg (· ⋙ (mode U).readout) d.functor_eq) ≪≫
    (mode D).transportReadout (mode U) α

/-- The coefficient comparison uses precisely the given strong
transformation on the total model category. -/
def Coefficient.readout (d : Coefficient D V α) :
    d.functor ⋙ (mode V).readout ≅ (mode D).readout ⋙
      mapChanges (Pseudofunctor.CoGrothendieck.map α) :=
  eqToIso (congrArg (· ⋙ (mode V).readout) d.functor_eq) ≪≫
    (mode D).transportReadout (mode V) α

section Family

variable {B : Type m} [Category.{n} B]
variable (P : CoefficientTheoryFamily.{m,j,n,b,max u v,t} B J)
variable (D : ∀ b : B, Carriers.{j,b,t,u,v,w} C (P.obj (.mk b)))

/-- The unit is inherited from the original coherent model family on all
comparisons, with the object calculation given by direct restriction. -/
def contextUnit (b₀ : B)
    (d : Context (D b₀) (D b₀) (P.map (𝟙 b₀).toLoc)) :
    d.functor ≅ 𝟭 (mode (D b₀)).Comparisons :=
  eqToIso d.functor_eq ≪≫ P.primitiveUnit (fun b₁ => mode (D b₁)) b₀

/-- Two successive declaration restrictions inherit the compositor of
the actual model family, including its action on endpoint comparisons. -/
def contextComposition {x y z : B} (f : x ⟶ y) (g : y ⟶ z)
    (d : Context (D x) (D y) (P.map f.toLoc))
    (e : Context (D y) (D z) (P.map g.toLoc))
    (h : Context (D x) (D z) (P.map (f ≫ g).toLoc)) :
    h.functor ≅ d.functor ⋙ e.functor :=
  eqToIso h.functor_eq ≪≫ P.primitiveComposition (fun b₁ => mode (D b₁)) f g ≪≫
    eqToIso (congrArg₂ (fun L R => L ⋙ R) d.functor_eq.symm e.functor_eq.symm)

variable (ambient : B → Cat.{v,w})
variable (V : ∀ b₀ : B, Carriers.{j,b,t,u,v,w} (ambient b₀) (P.obj (.mk b₀)))

/-- Unit of the direct coefficient action over the given coefficient family. -/
def coefficientUnit (b₀ : B) (d : Coefficient (V b₀) (V b₀) (P.map (𝟙 b₀).toLoc)) :
    d.functor ≅ 𝟭 (mode (V b₀)).Comparisons :=
  eqToIso d.functor_eq ≪≫ P.primitiveUnit (fun b₁ => mode (V b₁)) b₀

/-- Direct coefficient change composes by the given model compositor
even when the carrier categories at the three coefficients differ. -/
def coefficientComposition {x y z : B} (f : x ⟶ y) (g : y ⟶ z)
    (d : Coefficient (V x) (V y) (P.map f.toLoc))
    (e : Coefficient (V y) (V z) (P.map g.toLoc))
    (h : Coefficient (V x) (V z) (P.map (f ≫ g).toLoc)) :
    h.functor ≅ d.functor ⋙ e.functor :=
  eqToIso h.functor_eq ≪≫ P.primitiveComposition (fun b₁ => mode (V b₁)) f g ≪≫
    eqToIso (congrArg₂ (fun L R => L ⋙ R) d.functor_eq.symm e.functor_eq.symm)

end Family

/-- Composing semantic transports cancels the middle carrier-image
equivalence. The remaining comparison is the compositor of the actual
Grothendieck map on the two model transformations. -/
def join {F G H : TheorySemantics.{j,b,t,z} J}
    (A : PrimitiveTheoryMode F) (B : PrimitiveTheoryMode G) (T : PrimitiveTheoryMode H)
    (a : F ⟶ G) (b : G ⟶ H) :
    A.transport B a ⋙ B.transport T b ≅ A.transport T (a ≫ b) :=
  let first := mapChanges (Pseudofunctor.CoGrothendieck.map a)
  let second := mapChanges (Pseudofunctor.CoGrothendieck.map b)
  let cut := Functor.isoWhiskerLeft (A.readout ⋙ first)
    (Functor.isoWhiskerRight B.equivalence.counitIso (second ⋙ T.inverse))
  let merge := (mapChangesComp _ _).symm ≪≫
    (mapChangesIso (Pseudofunctor.CoGrothendieck.mapCompIso a b)).symm
  cut ≪≫ Functor.isoWhiskerLeft A.readout (Functor.isoWhiskerRight merge T.inverse)

/-- An independent coefficient and declaration restriction commute through
the given modification of the model transformations. Both routes act by
their direct formulas, including their effect on moving theory comparisons. -/
def coefficientInterchange {F₀ F₁ F₂ F₃ : TheorySemantics.{j,b,t,max u v} J}
    {A : Carriers.{j,b,t,u,v,w} C F₀} {B : Carriers.{j,b,t,u,v,w} C F₁}
    {T : Carriers.{j,b,t,u,v,w'} C' F₂} {Z : Carriers.{j,b,t,u,v,w'} C' F₃}
    {a : F₀ ⟶ F₁} {b : F₁ ⟶ F₃} {c : F₀ ⟶ F₂} {d : F₂ ⟶ F₃}
    (first : Context A B a) (small : Coefficient B Z b)
    (large : Coefficient A T c) (last : Context T Z d)
    (χ : a ≫ b ≅ c ≫ d) :
    first.functor ⋙ small.functor ≅ large.functor ⋙ last.functor :=
  eqToIso (congrArg₂ (fun L R => L ⋙ R) first.functor_eq small.functor_eq) ≪≫
    join (mode A) (mode B) (mode Z) a b ≪≫
    Functor.isoWhiskerLeft (mode A).readout
      (Functor.isoWhiskerRight (mapChangesIso (CoefficientTheoryFamily.totalModification χ))
        (mode Z).inverse) ≪≫
    (join (mode A) (mode T) (mode Z) c d).symm ≪≫
    eqToIso (congrArg₂ (fun L R => L ⋙ R) large.functor_eq.symm last.functor_eq.symm)

end SHIGURE.SemanticChanges.PrimitiveIndexedDirectRestriction
