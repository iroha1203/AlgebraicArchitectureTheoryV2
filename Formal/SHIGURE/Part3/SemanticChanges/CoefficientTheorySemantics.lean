import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily
import Formal.SHIGURE.Part3.SemanticChanges.TensorStructuralWiring
import Formal.SHIGURE.Part2.Recovery.CopyingBaseChange
import Formal.SHIGURE.Part2.Recovery.LocalLawDescent
import Formal.SHIGURE.Part2.Families.SignatureRenameEvaluation
import Formal.SHIGURE.Part2.Families.AffineRealizations
import Formal.SHIGURE.Part2.Tensor.DomainBaseChange
import Formal.SHIGURE.Part2.Tensor.ExpressionBaseChange
import Formal.SHIGURE.Part2.Tensor.CoefficientPoints
import Formal.SHIGURE.Part2.Descent.ExpressionNaturality
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Interpretation of copying models and typed tensor substitutions

## Implementation notes

Copying predicates are interpreted in the sheaf, including local disjunction and
existential quantification. A functional term graph therefore returns a unique section
even when the witnesses for its internal formula exist only on a cover. Tensor programs
take arguments in the reindexed tensor of the original finite list, with no
injectivity requirement on the sort map.
-/

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u v w

noncomputable section
namespace SHIGURE.SemanticChanges

open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Strict theory pullbacks on the coefficient pseudofunctors, before currying. -/
structure TheoryRows.{bu,bv,iu,iv,cu,cv} (B : Type bu) (I : Type iu) [Category.{bv} B] [Category.{iv} I] where
  coeff : I → Pseudofunctor (LocallyDiscrete B) Cat.{cv,cu}
  pull (R : B) {X Y : I} (i : X ⟶ Y) : (coeff X).obj (.mk R) ⟶ (coeff Y).obj (.mk R)
  pull_id (R : B) (X : I) : pull R (𝟙 X) = 𝟙 _
  pull_comp (R : B) {X Y Z : I} (i : X ⟶ Y) (j : Y ⟶ Z) :
    pull R (i ≫ j) = pull R i ≫ pull R j
  square {R S : B} (f : R ⟶ S) {X Y : I} (i : X ⟶ Y) :
    pull R i ≫ (coeff Y).map f.toLoc = (coeff X).map f.toLoc ≫ pull S i

universe bu bv iu iv cu cv

namespace TheoryRows

variable {B : Type bu} {I : Type iu} [Category.{bv} B] [Category.{iv} I]
variable (D : TheoryRows.{bu,bv,iu,iv,cu,cv} B I)

/-- The functor on theories at a fixed coefficient object. -/
def row (R : B) : I ⥤ Cat.{cv,cu} where
  obj X := (D.coeff X).obj (.mk R)
  map := D.pull R
  map_id := D.pull_id R
  map_comp := D.pull_comp R

/-- A coefficient morphism induces a strong transformation between rows. -/
def change {R S : B} (f : R ⟶ S) :
    (D.row R).toPseudoFunctor' ⟶ (D.row S).toPseudoFunctor' where
  app X := (D.coeff X.as).map f.toLoc
  naturality i := eqToIso (D.square f i.as)
  naturality_naturality θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    have e : θ = 𝟙 _ := Subsingleton.elim _ _
    rw [e]
    simp
  naturality_id X := by
    simp only [Functor.toPseudoFunctor'_mapId, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]
  naturality_comp i j := by
    simp only [Functor.toPseudoFunctor'_mapComp, Strict.associator_eqToIso, eqToIso.hom,
      eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- Theory pullback commutes with two successive coefficient changes. -/
theorem comp_square {R S U : B} (f : R ⟶ S) (g : S ⟶ U) {X Y : I} (i : X ⟶ Y) :
    D.pull R i ≫ ((D.coeff Y).map f.toLoc ≫ (D.coeff Y).map g.toLoc) =
      ((D.coeff X).map f.toLoc ≫ (D.coeff X).map g.toLoc) ≫ D.pull U i := by
  rw [← Category.assoc, D.square f i, Category.assoc, D.square g i, Category.assoc]

/-- Identify the identity row transformation's naturality cell with equality transport.
This lets coefficient-unit naturality be used as the modification condition in Setting 7.1. -/
private theorem id_cell (R : B) {X Y : LocallyDiscrete I} (i : X ⟶ Y) :
    ((Pseudofunctor.StrongTrans.id (D.row R).toPseudoFunctor').naturality i).hom =
      eqToHom (show D.pull R i.as ≫ 𝟙 _ = 𝟙 _ ≫ D.pull R i.as by simp) := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext M
  simp [Pseudofunctor.StrongTrans.id]
  rfl

/-- Expose the composite row transformation's naturality cell as the transport around
the two coefficient squares, so a coefficient compositor can be assembled into a modification. -/
private theorem comp_cell {R S U : B} (f : R ⟶ S) (g : S ⟶ U)
    {X Y : LocallyDiscrete I} (i : X ⟶ Y) :
    ((D.change f ≫ D.change g).naturality i).hom = eqToHom (D.comp_square f g i.as) := by
  simp [change, Strict.associator_eqToIso, -eqToHom_refl, -eqToIso_refl]

/-- The naturality square for the coefficient unit at one theory morphism. -/
abbrev UnitAt (R : B) {X Y : I} (i : X ⟶ Y) : Prop :=
  D.pull R i ◁ ((D.coeff Y).mapId (.mk R)).hom ≫
      eqToHom (show D.pull R i ≫ 𝟙 _ = 𝟙 _ ≫ D.pull R i by simp) =
    eqToHom (D.square (𝟙 R) i) ≫ ((D.coeff X).mapId (.mk R)).hom ▷ D.pull R i

/-- Naturality of the coefficient unit across all theory morphisms. -/
abbrev UnitNatural (R : B) := ∀ {X Y : I} (i : X ⟶ Y), D.UnitAt R i

/-- The naturality square for coefficient composition at one theory morphism. -/
abbrev CompAt {R S U : B} (f : R ⟶ S) (g : S ⟶ U) {X Y : I} (i : X ⟶ Y) : Prop :=
  D.pull R i ◁ ((D.coeff Y).mapComp f.toLoc g.toLoc).hom ≫ eqToHom (D.comp_square f g i) =
    eqToHom (D.square (f ≫ g) i) ≫ ((D.coeff X).mapComp f.toLoc g.toLoc).hom ▷ D.pull U i

/-- Naturality of coefficient composition across all theory morphisms. -/
abbrev CompNatural {R S U : B} (f : R ⟶ S) (g : S ⟶ U) :=
  ∀ {X Y : I} (i : X ⟶ Y), D.CompAt f g i

/-- Turn heterogeneous equality of tested arrows into a commuting rectangle with
explicit endpoint transports. This is the final transport step in the faithful-test coherence argument. -/
private theorem rectangle_of_heq {H : Type*} [Category* H] {A A' Z Z' : H}
    (a : A ⟶ Z) (b : A' ⟶ Z') (e : A = A') (h : Z = Z') (w : HEq a b) :
    a ≫ eqToHom h = eqToHom e ≫ b := by
  subst A'
  subst Z'
  simpa using eq_of_heq w

/-- Evaluate a modification square in a jointly faithful family. This transports
only ordinary homs in the target category of the tests. -/
theorem rectangle_by_tests {C D E H : Cat.{cv,cu}} {p : C ⟶ D} {q : E ⟶ H}
    {l l' : C ⟶ E} {r r' : D ⟶ H} (a : l ⟶ l') (b : r ⟶ r')
    (e : p ≫ r = l ≫ q) (e' : p ≫ r' = l' ≫ q)
    {L V : Type*} [Category* V] (test : L → (H ⥤ V))
    (separate : ∀ {M N : H} {f g : M ⟶ N}, (∀ s, (test s).map f = (test s).map g) → f = g)
    (components : ∀ M s, HEq ((test s).map (b.toNatTrans.app (p.toFunctor.obj M)))
      ((test s).map (q.toFunctor.map (a.toNatTrans.app M)))) :
    p ◁ b ≫ eqToHom e' = eqToHom e ≫ a ▷ q := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext M
  apply separate
  intro s
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.eqToHom_app,
    Functor.map_comp, eqToHom_map]
  exact rectangle_of_heq _ _ _ _ (components M s)

/-- Discharge rowwise unit naturality when each coefficient pseudofunctor's unit
is induced by equality of functors; no additional compatibility premise is needed for the transports. -/
private theorem unitOfTransport (R : B)
    (h : ∀ X, ∃ e : (D.coeff X).map (𝟙 (.mk R)) = 𝟙 _,
      (D.coeff X).mapId (.mk R) = eqToIso e) : D.UnitNatural R := by
  intro X Y i
  obtain ⟨eX, hX⟩ := h X
  obtain ⟨eY, hY⟩ := h Y
  unfold UnitAt
  rw [hX, hY]
  simp only [eqToIso.hom, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- Discharge rowwise compositor naturality when coefficient compositors are
equality transports, using the two endpoints of each theory-pullback square. -/
private theorem compOfTransport {R S U : B} (f : R ⟶ S) (g : S ⟶ U)
    (h : ∀ X, ∃ e : (D.coeff X).map (f.toLoc ≫ g.toLoc) =
        (D.coeff X).map f.toLoc ≫ (D.coeff X).map g.toLoc,
      (D.coeff X).mapComp f.toLoc g.toLoc = eqToIso e) : D.CompNatural f g := by
  intro X Y i
  obtain ⟨eX, hX⟩ := h X
  obtain ⟨eY, hY⟩ := h Y
  unfold CompAt
  rw [hX, hY]
  simp only [eqToIso.hom, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- Package the coefficient units into the unit modification for the assembled
family. The supplied rowwise naturality proves compatibility with every theory morphism. -/
private def unitMod (R : B) (h : D.UnitNatural R) :
    D.change (𝟙 R) ≅ 𝟙 (D.row R).toPseudoFunctor' :=
  Pseudofunctor.StrongTrans.isoMk (fun X => (D.coeff X.as).mapId (.mk R)) (by
    intro X Y i
    change D.pull R i.as ◁ ((D.coeff Y.as).mapId (.mk R)).hom ≫
      ((Pseudofunctor.StrongTrans.id (D.row R).toPseudoFunctor').naturality i).hom = _
    rw [D.id_cell R i]
    exact h i.as)

/-- Package coefficient compositors into the composition modification for Setting 7.1.
The supplied naturality condition relates them across the theory-pullback squares. -/
private def compMod {R S U : B} (f : R ⟶ S) (g : S ⟶ U) (h : D.CompNatural f g) :
    D.change (f ≫ g) ≅ D.change f ≫ D.change g :=
  Pseudofunctor.StrongTrans.isoMk (fun X => (D.coeff X.as).mapComp f.toLoc g.toLoc) (by
    intro X Y i
    rw [D.comp_cell f g i]
    exact h i.as)

/-- Read an equality transport between strong transformations at one theory.
This reduces the assembled family's coherence equations to coefficientwise pseudofunctor coherence. -/
private theorem mod_transport {F G : Pseudofunctor (LocallyDiscrete I) Cat.{cv,cu}}
    {a b : F ⟶ G} (p : a = b) (X : LocallyDiscrete I) :
    (eqToHom p).as.app X = eqToHom (congrArg (fun t : F ⟶ G => t.app X) p) := by
  cases p
  rfl

/-- Assemble the rows and their unit and composition modifications into a pseudofunctor. -/
def assemble (unit : ∀ R, D.UnitNatural R)
    (comp : ∀ {R S U : B} (f : R ⟶ S) (g : S ⟶ U), D.CompNatural f g) :
    Pseudofunctor (LocallyDiscrete B) (Pseudofunctor (LocallyDiscrete I) Cat.{cv,cu}) := by
  refine LocallyDiscrete.mkPseudofunctor (fun R => (D.row R).toPseudoFunctor')
    (fun f => D.change f) (fun R => D.unitMod R (unit R))
    (fun f g => D.compMod f g (comp f g)) ?_ ?_ ?_
  · intro R S U V f g h
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro X
    rw [mod_transport]
    simpa [compMod, Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom] using
      ((D.coeff X.as).map₂_associator f.toLoc g.toLoc h.toLoc).symm
  · intro R S f
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro X
    rw [mod_transport]
    simpa [unitMod, compMod, Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom] using
      ((D.coeff X.as).map₂_left_unitor f.toLoc).symm
  · intro R S f
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro X
    rw [mod_transport]
    simpa [unitMod, compMod, Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom] using
      ((D.coeff X.as).map₂_right_unitor f.toLoc).symm

/-- Compare equality transport in `Cat` with its ordinary natural isomorphism.
This identifies the assembled interchange with the functor equality used to construct it. -/
private theorem natIso_transport {C E : Cat.{cv,cu}} {F G : C ⟶ E} (p : F = G) :
    Cat.Hom.toNatIso (eqToIso p) = eqToIso (congrArg Cat.Hom.toFunctor p) := by
  cases p
  rfl

/-- Compare the inverse of a transported `Cat` isomorphism with ordinary inverse
transport, as required when reading the assembled theory unit and composition comparisons. -/
private theorem natIso_transport_symm {C E : Cat.{cv,cu}} {F G : C ⟶ E} (p : F = G) :
    (Cat.Hom.toNatIso (eqToIso p)).symm = eqToIso (congrArg Cat.Hom.toFunctor p).symm := by
  cases p
  rfl

section

variable {J : Type iu} [Category.{iv} J] (A : TheoryRows.{bu,bv,iu,iv,cu,cv} B Jᵒᵖ)
variable (hu : ∀ R, A.UnitNatural R) (hc : ∀ {R S U : B} (f : R ⟶ S) (g : S ⟶ U), A.CompNatural f g)

/-- The theory unit of the assembled family is induced by the identity law of the row. -/
theorem readUnit (R : B) (T : J) :
    CoefficientTheoryFamily.theoryUnit (A.assemble hu hc) R T =
      eqToIso (congrArg Cat.Hom.toFunctor (A.pull_id R (op T))).symm :=
  natIso_transport_symm _

/-- The theory composition isomorphism is induced by the composition law of the row. -/
theorem readComp (R : B) {X Y Z : J} (f : X ⟶ Y) (g : Y ⟶ Z) :
    CoefficientTheoryFamily.theoryComposition (A.assemble hu hc) R f g =
      eqToIso (congrArg Cat.Hom.toFunctor (A.pull_comp R g.op f.op)).symm :=
  natIso_transport_symm _

/-- The coefficient unit of the assembled family is the unit of its coefficient pseudofunctor. -/
theorem readCoeffUnit (R : B) (T : J) :
    CoefficientTheoryFamily.coefficientUnit (A.assemble hu hc) R T = Cat.Hom.toNatIso ((A.coeff (op T)).mapId (.mk R)) := rfl

/-- The coefficient composition isomorphism is the inverse compositor of the coefficient pseudofunctor. -/
theorem readCoeffComp {R S U : B} (f : R ⟶ S) (g : S ⟶ U) (T : J) :
    CoefficientTheoryFamily.coefficientComposition (A.assemble hu hc) f g T =
      (Cat.Hom.toNatIso ((A.coeff (op T)).mapComp f.toLoc g.toLoc)).symm := rfl

/-- The interchange isomorphism of the assembled family is induced by its commuting square. -/
theorem readInterchange {R S : B} (f : R ⟶ S) {X Y : J} (i : X ⟶ Y) :
    CoefficientTheoryFamily.interchange (A.assemble hu hc) f i =
      eqToIso (congrArg Cat.Hom.toFunctor (A.square f i.op)) :=
  natIso_transport _

end

end TheoryRows

namespace CopyingTheory
open SHIGURE.Copying

variable {S T W : Theory.{u}} {B B' : Scheme.{u}}

/-- Chapter 4's locally split structures with all preserving sheaf morphisms. -/
abbrev Models (T : Theory.{u}) (B : Scheme.{u}) := (zariskiCopyingProperty T B).FullSubcategory

/-- Membership of a retyped tuple in the sheaf interpretation of a formula. -/
def predicate (i : Interpretation S T) (A : Models T B) {Γ : List S.signature.SortType}
    (p : Formula T.signature (Γ.map i.onSort)) :=
  (A.obj.interpretFormula p).preimage (renameTuple i.onSort A.obj.carrier Γ)

/-- The sheaf interpretation of the graph of a translated operation. -/
def Graph (i : Interpretation S T) (A : Models T B) (op : Operation S.signature)
    (U : (Over B)ᵒᵖ) (x : (sheafTuple (A.obj.carrier ∘ i.onSort) op.arity.inputs).val.obj U)
    (y : (A.obj.carrier (i.onSort op.arity.output)).val.obj U) : Prop :=
  Assignment.cons (X := fun s => (A.obj.carrier s).val.obj U) (s := i.onSort op.arity.output) y
    ((renameTuple i.onSort A.obj.carrier op.arity.inputs).val.app U x) ∈
    (A.obj.interpretFormula (i.translation.operation op).graph).carrier.obj U

/-- API for translating native derivations on the existing locally split cover. -/
private theorem derived_law (A : Models T B) {Γ : List T.signature.SortType}
    {p q : Formula T.signature Γ} (d : Derivation T p q) :
    A.obj.holdsLaw (⟨Γ, p, q⟩ : Law T.signature) := by
  obtain ⟨C, split⟩ := A.property.1
  apply holdsLaw_of_openCover C A.obj
  intro j
  obtain ⟨M, ⟨e⟩⟩ := split j
  apply SheafStructure.holdsLaw_of_iso e.symm
  exact constantStructure_holdsLaw M.obj _ (d.sound M.obj M.property)

/-- Sectionwise computation of restriction on a head and tail tuple. -/
private theorem tuple_restrict_cons {C : Type v} [Category.{w} C]
    {J : GrothendieckTopology C} {K : Type u} (A : K → Sheaf J (Type u))
    {Γ : List K} {s : K} {U V : Cᵒᵖ} (g : U ⟶ V)
    (y : (A s).val.obj U) (x : (sheafTuple A Γ).val.obj U) :
    (sheafTuple A (s :: Γ)).val.map g
      (Assignment.cons (X := fun t => (A t).val.obj U) y x) =
    Assignment.cons (X := fun t => (A t).val.obj V) ((A s).val.map g y)
      ((sheafTuple A Γ).val.map g x) := by
  apply Assignment.ext
  intro t v
  cases v <;> rfl

/-- Sectionwise computation of a preserving tuple map on a head and tail. -/
private theorem tuple_map_cons {C : Type v} [Category.{w} C]
    {J : GrothendieckTopology C} {K : Type u} {A D : K → Sheaf J (Type u)}
    (h : ∀ t, A t ⟶ D t) {Γ : List K} {s : K} (U : Cᵒᵖ)
    (y : (A s).val.obj U) (x : (sheafTuple A Γ).val.obj U) :
    (sheafTupleMap h (s :: Γ)).val.app U
      (Assignment.cons (X := fun t => (A t).val.obj U) y x) =
    Assignment.cons (X := fun t => (D t).val.obj U) ((h s).val.app U y)
      ((sheafTupleMap h Γ).val.app U x) := by
  apply Assignment.ext
  intro t v
  cases v <;> rfl

/-- Sectionwise computation of variable renaming without relying on delta matching. -/
private theorem tuple_rename_apply {C : Type v} [Category.{w} C]
    {J : GrothendieckTopology C} {K : Type u} (A : K → Sheaf J (Type u))
    {Γ Δ : List K} (ρ : Renaming Γ Δ) (U : Cᵒᵖ) (a : (sheafTuple A Δ).val.obj U) :
    (sheafTupleRename A ρ).val.app U a =
      Assignment.pull (X := fun t => (A t).val.obj U) a ρ := rfl

/-- Sectionwise computation of sort retyping without inverse-family inference. -/
private theorem tuple_retype_apply {K L : Type u} (g : K → L) (A : L → ZariskiSheaf B)
    (Γ : List K) (U : (Over B)ᵒᵖ) (a : (sheafTuple (A ∘ g) Γ).val.obj U) :
    (renameTuple g A Γ).val.app U a =
      Assignment.mapSorts (X := fun t => (A t).val.obj U) g a := rfl

/-- API for restriction of the translated operation graph. -/
private theorem graph_restrict (i : Interpretation S T) (A : Models T B)
    (op : Operation S.signature) {U V : (Over B)ᵒᵖ} (g : U ⟶ V)
    {x : (sheafTuple (A.obj.carrier ∘ i.onSort) op.arity.inputs).val.obj U}
    {y : (A.obj.carrier (i.onSort op.arity.output)).val.obj U}
    (h : Graph i A op U x y) :
    Graph i A op V
      ((sheafTuple (A.obj.carrier ∘ i.onSort) op.arity.inputs).val.map g x)
      ((A.obj.carrier (i.onSort op.arity.output)).val.map g y) := by
  have h' := (A.obj.interpretFormula (i.translation.operation op).graph).carrier.map g h
  have hn := FunctorToTypes.naturality _ _
    (renameTuple i.onSort A.obj.carrier op.arity.inputs).val g x
  change (sheafTuple A.obj.carrier
    (i.onSort op.arity.output :: op.arity.inputs.map i.onSort)).val.map g
      (Assignment.cons (X := fun s => (A.obj.carrier s).val.obj U) y
        ((renameTuple i.onSort A.obj.carrier op.arity.inputs).val.app U x)) ∈
    (A.obj.interpretFormula (i.translation.operation op).graph).carrier.obj V at h'
  rw [tuple_restrict_cons] at h'
  rw [← hn] at h'
  exact h'

/-- API for mapping the translated graph by every preserving sheaf morphism. -/
private theorem graph_map (i : Interpretation S T) {A D : Models T B}
    (h : A ⟶ D) (op : Operation S.signature) (U : (Over B)ᵒᵖ)
    {x : (sheafTuple (A.obj.carrier ∘ i.onSort) op.arity.inputs).val.obj U}
    {y : (A.obj.carrier (i.onSort op.arity.output)).val.obj U}
    (hy : Graph i A op U x y) :
    Graph i D op U
      ((sheafTupleMap (fun s => h.hom.onSort (i.onSort s)) op.arity.inputs).val.app U x)
      ((h.hom.onSort (i.onSort op.arity.output)).val.app U y) := by
  have hm := h.hom.preservesFormula (i.translation.operation op).graph U _ hy
  have ht := Assignment.mapSorts_map
    (X := fun s => (A.obj.carrier s).val.obj U)
    (Y := fun s => (D.obj.carrier s).val.obj U)
    i.onSort x (fun s => (h.hom.onSort s).val.app U)
  rw [tuple_map_cons] at hm
  change Assignment.cons (X := fun s => (D.obj.carrier s).val.obj U)
    ((h.hom.onSort (i.onSort op.arity.output)).val.app U y)
    (((x.map (fun s => (h.hom.onSort (i.onSort s)).val.app U))).mapSorts
      (X := fun s => (D.obj.carrier s).val.obj U) i.onSort) ∈
    (D.obj.interpretFormula (i.translation.operation op).graph).carrier.obj U
  rw [ht]
  exact hm

/-- API for mapping a translated relation or partial domain. -/
private theorem predicate_map (i : Interpretation S T) {A D : Models T B}
    (h : A ⟶ D) {Γ : List S.signature.SortType}
    (p : Formula T.signature (Γ.map i.onSort)) (U : (Over B)ᵒᵖ)
    {x : (sheafTuple (A.obj.carrier ∘ i.onSort) Γ).val.obj U}
    (hx : x ∈ (predicate i A p).carrier.obj U) :
    (sheafTupleMap (fun s => h.hom.onSort (i.onSort s)) Γ).val.app U x ∈
      (predicate i D p).carrier.obj U := by
  have hm := h.hom.preservesFormula p U _ hx
  change (((x.map fun s => (h.hom.onSort (i.onSort s)).val.app U)).mapSorts
    (X := fun s => (D.obj.carrier s).val.obj U) i.onSort) ∈
    (D.obj.interpretFormula p).carrier.obj U
  change ((x.mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort).map
    fun s => (h.hom.onSort s).val.app U) ∈ (D.obj.interpretFormula p).carrier.obj U at hm
  have ht := Assignment.mapSorts_map
    (X := fun s => (A.obj.carrier s).val.obj U)
    (Y := fun s => (D.obj.carrier s).val.obj U)
    i.onSort x (fun s => (h.hom.onSort s).val.app U)
  rw [ht]
  exact hm

/-- API for the ordinary variable-renaming action on interpreted positive formulas. -/
private theorem mem_formula_rename
    {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    {sig : Signature.{u}} (A : SheafStructure sig J)
    {Γ Δ : List sig.SortType} (p : Formula sig Γ) (ρ : Renaming Γ Δ)
    (U : Cᵒᵖ) (a : (sheafTuple A.carrier Δ).val.obj U) :
    a ∈ (A.interpretFormula (p.rename ρ)).carrier.obj U ↔
      (sheafTupleRename A.carrier ρ).val.app U a ∈
        (A.interpretFormula p).carrier.obj U := by
  induction p generalizing Δ U with
  | atom p =>
    simpa only [Formula.rename_atom, SheafStructure.interpretFormula,
      SheafStructure.mem_interpretAtom_iff_sections] using p.holds_rename ρ (A.sections U) a
  | truth =>
    exact ⟨fun _ => SheafPredicate.mem_truth _ _, fun _ => SheafPredicate.mem_truth _ _⟩
  | falsehood => rfl
  | conj p q hp hq =>
    exact and_congr (hp ρ U a) (hq ρ U a)
  | disj p q hp hq =>
    simp only [Formula.rename_disj, SheafStructure.interpretFormula, SheafPredicate.mem_disj_iff]
    have hs :
        ((A.interpretFormula (p.rename ρ)).carrier ⊔
          (A.interpretFormula (q.rename ρ)).carrier).sieveOfSection a =
        ((A.interpretFormula p).carrier ⊔
          (A.interpretFormula q).carrier).sieveOfSection
            ((sheafTupleRename A.carrier ρ).val.app U a) := by
      ext V g
      exact or_congr (hp ρ (op V) ((sheafTuple A.carrier Δ).val.map g.op a))
        (hq ρ (op V) ((sheafTuple A.carrier Δ).val.map g.op a))
    rw [hs]
  | @ex Γ s p ih =>
    simp only [Formula.rename_ex, SheafStructure.interpretFormula, SheafPredicate.mem_existsAlong_iff]
    have hs :
        (Subfunctor.range
          ((A.interpretFormula (p.rename (Renaming.lift ρ))).carrier.ι ≫
            (sheafTupleRename A.carrier (fun i => Var.there (t := s) i)).val)).sieveOfSection a =
        (Subfunctor.range
          ((A.interpretFormula p).carrier.ι ≫
            (sheafTupleRename A.carrier (fun i => Var.there (t := s) i)).val)).sieveOfSection
              ((sheafTupleRename A.carrier ρ).val.app U a) := by
      ext V g
      constructor
      · rintro ⟨⟨b, hb⟩, he⟩
        refine ⟨⟨b.pull (Renaming.lift ρ), (ih (Renaming.lift ρ) (op V) b).mp hb⟩, ?_⟩
        change b.tail = (sheafTuple A.carrier Δ).val.map g.op a at he
        change (b.pull (Renaming.lift ρ)).tail =
          ((sheafTuple A.carrier Δ).val.map g.op a).pull ρ
        exact congrArg (fun e => e.pull ρ) he
      · rintro ⟨⟨b, hb⟩, he⟩
        let c := Assignment.cons (X := fun t => (A.carrier t).val.obj (op V))
          b.head ((sheafTuple A.carrier Δ).val.map g.op a)
        have hc : c.pull (Renaming.lift ρ) = b := by
          change b.tail = ((sheafTuple A.carrier Δ).val.map g.op a).pull ρ at he
          rw [Assignment.pull_lift_cons, ← he, Assignment.cons_head_tail]
        refine ⟨⟨c, (ih (Renaming.lift ρ) (op V) c).mpr ?_⟩, ?_⟩
        · rw [tuple_rename_apply, hc]
          exact hb
        · rfl
    rw [hs]

/-- API for single valuedness of a translated term graph in a copying model. -/
private theorem term_graph_unique (A : Models T B) {Γ : List T.signature.SortType}
    {s : T.signature.SortType} (t : Term T.signature Γ s) (U : (Over B)ᵒᵖ)
    (x : (sheafTuple A.obj.carrier Γ).val.obj U)
    {y z : (A.obj.carrier s).val.obj U}
    (hy : Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) y x ∈ (A.obj.interpretFormula t.graph).carrier.obj U)
    (hz : Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) z x ∈ (A.obj.interpretFormula t.graph).carrier.obj U) : y = z := by
  let ρ : Renaming Γ (s :: s :: Γ) := fun i => .there (.there i)
  let a : (sheafTuple A.obj.carrier (s :: s :: Γ)).val.obj U :=
    Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) y
      (Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) z x)
  have hl := derived_law A (Derivation.termGraphFunctional (T := T) t ρ .here (.there .here))
  have hyp : a ∈
      (A.obj.interpretFormula ((t.graphAt ρ .here).conj (t.graphAt ρ (.there .here)))).carrier.obj U := by
    constructor
    · rw [t.graphAt_eq_rename_graph]
      apply (mem_formula_rename A.obj t.graph (Renaming.cons .here ρ) U a).mpr
      rw [tuple_rename_apply]
      have he : a.pull (Renaming.cons .here ρ) =
          Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) y x := by
        apply Assignment.ext
        intro t v
        cases v <;> rfl
      rw [he]
      exact hy
    · rw [t.graphAt_eq_rename_graph]
      apply (mem_formula_rename A.obj t.graph (Renaming.cons (.there .here) ρ) U a).mpr
      rw [tuple_rename_apply]
      have he : a.pull (Renaming.cons (.there .here) ρ) =
          Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) z x := by
        apply Assignment.ext
        intro t v
        cases v <;> rfl
      rw [he]
      exact hz
  exact hl U hyp

/-- API for the unique-choice principle for the actual sheaf interpretation of term graphs. -/
private theorem term_graph_exists_unique (A : Models T B)
    {Γ : List T.signature.SortType} {s : T.signature.SortType}
    (t : Term T.signature Γ s) (U : (Over B)ᵒᵖ)
    (x : (sheafTuple A.obj.carrier Γ).val.obj U)
    (hx : x ∈ (A.obj.interpretFormula t.defined).carrier.obj U) :
    ∃! y : (A.obj.carrier s).val.obj U,
      Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) y x ∈ (A.obj.interpretFormula t.graph).carrier.obj U := by
  let J := Scheme.zariskiTopology.over B
  let P := A.obj.interpretFormula t.graph
  let project : sheafTuple A.obj.carrier (s :: Γ) ⟶ sheafTuple A.obj.carrier Γ :=
    sheafTupleRename A.obj.carrier (fun i => Var.there (t := s) i)
  let Q : Sieve U.unop := (Subfunctor.range (P.carrier.ι ≫ project.val)).sieveOfSection x
  have hQ : Q ∈ J U.unop := by
    rw [t.defined_eq_ex_graph] at hx
    exact hx
  let ys : Presieve.FamilyOfElements (A.obj.carrier s).val (Q : Presieve U.unop) :=
    fun V g hg => hg.choose.val.head
  have hy (V : Over B) (g : V ⟶ U.unop) (hg : Q g) :
      Assignment.cons (X := fun t => (A.obj.carrier t).val.obj (op V)) (ys g hg) ((sheafTuple A.obj.carrier Γ).val.map g.op x) ∈
        P.carrier.obj (op V) := by
    let b := hg.choose.val
    have he : b.tail = (sheafTuple A.obj.carrier Γ).val.map g.op x := hg.choose_spec
    have hp : b ∈ P.carrier.obj (op V) := hg.choose.property
    have he' : Assignment.cons (X := fun t => (A.obj.carrier t).val.obj (op V)) b.head
        ((sheafTuple A.obj.carrier Γ).val.map g.op x) = b :=
      (congrArg (Assignment.cons (X := fun t => (A.obj.carrier t).val.obj (op V)) b.head) he.symm).trans
        (Assignment.cons_head_tail b)
    change Assignment.cons (X := fun t => (A.obj.carrier t).val.obj (op V)) b.head
      ((sheafTuple A.obj.carrier Γ).val.map g.op x) ∈ P.carrier.obj (op V)
    rw [he']
    exact hp
  have hyc : ys.Compatible := by
    intro V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ he
    have h₁ := P.carrier.map g₁.op (hy V₁ f₁ hf₁)
    have h₂ := P.carrier.map g₂.op (hy V₂ f₂ hf₂)
    change (sheafTuple A.obj.carrier (s :: Γ)).val.map g₁.op
      (Assignment.cons (X := fun t => (A.obj.carrier t).val.obj (op V₁))
        (ys f₁ hf₁) ((sheafTuple A.obj.carrier Γ).val.map f₁.op x)) ∈ P.carrier.obj (op W) at h₁
    change (sheafTuple A.obj.carrier (s :: Γ)).val.map g₂.op
      (Assignment.cons (X := fun t => (A.obj.carrier t).val.obj (op V₂))
        (ys f₂ hf₂) ((sheafTuple A.obj.carrier Γ).val.map f₂.op x)) ∈ P.carrier.obj (op W) at h₂
    rw [tuple_restrict_cons] at h₁ h₂
    have he' :
        (sheafTuple A.obj.carrier Γ).val.map g₁.op
          ((sheafTuple A.obj.carrier Γ).val.map f₁.op x) =
        (sheafTuple A.obj.carrier Γ).val.map g₂.op
          ((sheafTuple A.obj.carrier Γ).val.map f₂.op x) := by
      rw [← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply,
        ← op_comp, ← op_comp, he]
    apply term_graph_unique A t (op W)
      ((sheafTuple A.obj.carrier Γ).val.map g₁.op
        ((sheafTuple A.obj.carrier Γ).val.map f₁.op x))
    · exact h₁
    · rw [he']
      exact h₂
  have hs := ((isSheaf_iff_isSheaf_of_type J (A.obj.carrier s).val).mp
    (A.obj.carrier s).cond) Q hQ
  let y := hs.amalgamate ys hyc
  have hyp : Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) y x ∈ P.carrier.obj U := by
    apply (Subfunctor.isSheaf_iff _
      ((isSheaf_iff_isSheaf_of_type J _).mp (sheafTuple A.obj.carrier (s :: Γ)).cond)).mp P.isSheaf
    refine J.superset_covering ?_ hQ
    intro V g hg
    change (sheafTuple A.obj.carrier (s :: Γ)).val.map g.op
      (Assignment.cons (X := fun t => (A.obj.carrier t).val.obj U) y x) ∈ P.carrier.obj (op V)
    rw [tuple_restrict_cons, hs.valid_glue hyc g hg]
    exact hy V g hg
  exact ⟨y, hyp, fun z hz => term_graph_unique A t U x hz hyp⟩

/-- The totality derivation gives a functional graph over the whole argument sheaf. -/
theorem total_graph (i : Interpretation S T) (A : Models T B) (f : S.signature.Total) (U) (x) :
    ∃! y, Graph i A (.total f) U x y := by
  let t := i.translation.operation (.total f)
  let e := (renameTuple i.onSort A.obj.carrier (S.signature.totalArity f).inputs).val.app U x
  have hd : e ∈ (A.obj.interpretFormula t.defined).carrier.obj U :=
    derived_law A (i.total f) U (SheafPredicate.mem_truth U e)
  exact term_graph_exists_unique A t U e hd

/-- The distinguished quantity also has a provably total graph. -/
theorem quantity_graph (i : Interpretation S T) (A : Models T B) (q : S.signature.Quantity) (U) (x) :
    ∃! y, Graph i A (.quantity q) U x y := by
  let t := i.translation.operation (.quantity q)
  let e := (renameTuple i.onSort A.obj.carrier (S.signature.quantityArity q).inputs).val.app U x
  have hd : e ∈ (A.obj.interpretFormula t.defined).carrier.obj U :=
    derived_law A (i.quantity q) U (SheafPredicate.mem_truth U e)
  exact term_graph_exists_unique A t U e hd

/-- Both domain derivations identify the precise domain of the translated partial graph. -/
theorem partial_graph (i : Interpretation S T) (A : Models T B) (p : S.signature.Partial) (U) (x) :
    x ∈ (predicate i A (i.translation.partialDomain p)).carrier.obj U ↔
      ∃! y, Graph i A (.partialOp p) U x y := by
  let t := i.translation.operation (.partialOp p)
  let e := (renameTuple i.onSort A.obj.carrier (S.signature.partialArity p).inputs).val.app U x
  constructor
  · intro hx
    exact term_graph_exists_unique A t U e (derived_law A (i.partialDefined p) U hx)
  · intro hx
    have hd : e ∈ (A.obj.interpretFormula t.defined).carrier.obj U := by
      rw [t.defined_eq_ex_graph]
      apply (Subfunctor.le_sheafify (Scheme.zariskiTopology.over B) _ ) U
      obtain ⟨y, hy, _⟩ := hx
      exact ⟨⟨Assignment.cons y e, hy⟩, rfl⟩
    exact derived_law A (i.definedPartial p) U hd

/-- Evaluate the written primitive translations; only choices of unique graph values occur. -/
def structurePullback (i : Interpretation S T) (A : Models T B) :
    SheafStructure S.signature (Scheme.zariskiTopology.over B) where
  carrier := A.obj.carrier ∘ i.onSort
  total f := ⟨{app := fun U => ↾fun x => (total_graph i A f U x).exists.choose,
               naturality := by
                 intro U V g
                 ext x
                 symm
                 exact (total_graph i A f V
                   ((sheafTuple (A.obj.carrier ∘ i.onSort) (S.signature.totalArity f).inputs).val.map g x)).unique
                   (graph_restrict i A (.total f) g (total_graph i A f U x).exists.choose_spec)
                   (total_graph i A f V
                     ((sheafTuple (A.obj.carrier ∘ i.onSort) (S.signature.totalArity f).inputs).val.map g x)).exists.choose_spec}⟩
  quantity q := ⟨{app := fun U => ↾fun x => (quantity_graph i A q U x).exists.choose,
                  naturality := by
                    intro U V g
                    ext x
                    symm
                    exact (quantity_graph i A q V
                      ((sheafTuple (A.obj.carrier ∘ i.onSort) (S.signature.quantityArity q).inputs).val.map g x)).unique
                      (graph_restrict i A (.quantity q) g (quantity_graph i A q U x).exists.choose_spec)
                      (quantity_graph i A q V
                        ((sheafTuple (A.obj.carrier ∘ i.onSort) (S.signature.quantityArity q).inputs).val.map g x)).exists.choose_spec}⟩
  relation r := predicate i A (i.translation.relation r)
  partialDomain p := predicate i A (i.translation.partialDomain p)
  partialValue p := ⟨{app := fun U => ↾fun x =>
                        ((partial_graph i A p U x.val).mp x.property).exists.choose,
                      naturality := by
                        intro U V g
                        ext x
                        let x' := (predicate i A (i.translation.partialDomain p)).toSheaf.val.map g x
                        symm
                        exact ((partial_graph i A p V x'.val).mp x'.property).unique
                          (graph_restrict i A (.partialOp p) g
                            ((partial_graph i A p U x.val).mp x.property).exists.choose_spec)
                          ((partial_graph i A p V x'.val).mp x'.property).exists.choose_spec}⟩

/-- API comparing primitive graph sections with their translated term graph. -/
private theorem pullback_graph_iff (i : Interpretation S T) (A : Models T B)
    (op : Operation S.signature) (U : (Over B)ᵒᵖ)
    (x : (sheafTuple (A.obj.carrier ∘ i.onSort) op.arity.inputs).val.obj U)
    (y : (A.obj.carrier (i.onSort op.arity.output)).val.obj U) :
    ((structurePullback i A).sections U).Graph op x y ↔ Graph i A op U x y := by
  cases op with
  | total f =>
    rw [Structure.graph_total_iff]
    exact ⟨fun h => h ▸ (total_graph i A f U x).exists.choose_spec,
      fun h => (total_graph i A f U x).unique (total_graph i A f U x).exists.choose_spec h⟩
  | quantity q =>
    rw [Structure.graph_quantity_iff]
    exact ⟨fun h => h ▸ (quantity_graph i A q U x).exists.choose_spec,
      fun h => (quantity_graph i A q U x).unique (quantity_graph i A q U x).exists.choose_spec h⟩
  | partialOp p =>
    rw [Structure.graph_partial_iff]
    constructor
    · rintro ⟨hd, he⟩
      exact he ▸ ((partial_graph i A p U x).mp hd).exists.choose_spec
    · intro hg
      have hd := (partial_graph i A p U x).mpr
        ⟨y, hg, fun z hz => term_graph_unique A (i.translation.operation (.partialOp p)) U
          ((renameTuple i.onSort A.obj.carrier (S.signature.partialArity p).inputs).val.app U x) hz hg⟩
      exact ⟨hd, ((partial_graph i A p U x).mp hd).unique
        ((partial_graph i A p U x).mp hd).exists.choose_spec hg⟩

/-- API for the atomic step of copying theory substitution. -/
private theorem pullback_atomic_iff (i : Interpretation S T) (A : Models T B)
    {Γ : List S.signature.SortType} (p : Atomic S.signature Γ)
    (U : (Over B)ᵒᵖ) (a : Assignment (fun s => (A.obj.carrier (i.onSort s)).val.obj U) Γ) :
    a ∈ ((structurePullback i A).interpretAtom p).carrier.obj U ↔
      (renameTuple i.onSort A.obj.carrier Γ).val.app U a ∈
        (A.obj.interpretFormula (i.translation.atomic p)).carrier.obj U := by
  rw [SheafStructure.mem_interpretAtom_iff_sections]
  cases p with
  | eq x y =>
    change (a x = a y) ↔
      (a.mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort) (x.mapSorts i.onSort) =
        (a.mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort) (y.mapSorts i.onSort)
    rw [Assignment.mapSorts_apply, Assignment.mapSorts_apply]
  | rel r vars =>
    rw [Atomic.holds_rel, Translation.atomic_rel, mem_formula_rename]
    change (a.pull vars).mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort ∈
        (A.obj.interpretFormula (i.translation.relation r)).carrier.obj U ↔
      (a.mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort).pull (vars.mapSorts i.onSort) ∈
        (A.obj.interpretFormula (i.translation.relation r)).carrier.obj U
    rw [Assignment.mapSorts_pull]
  | domain p vars =>
    rw [Atomic.holds_domain, Translation.atomic_domain, mem_formula_rename]
    change (a.pull vars).mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort ∈
        (A.obj.interpretFormula (i.translation.partialDomain p)).carrier.obj U ↔
      (a.mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort).pull (vars.mapSorts i.onSort) ∈
        (A.obj.interpretFormula (i.translation.partialDomain p)).carrier.obj U
    rw [Assignment.mapSorts_pull]
  | graph op vars y =>
    rw [Atomic.holds_graph, pullback_graph_iff, Translation.atomic_graph, mem_formula_rename]
    have same : (a.mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort).pull
        (Renaming.cons (y.mapSorts i.onSort) (vars.mapSorts i.onSort)) =
        Assignment.cons (X := fun s => (A.obj.carrier s).val.obj U)
          (s := i.onSort op.arity.output) (a y) ((a.pull vars).mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort) := by
      apply Assignment.ext
      intro s v
      cases v with
      | here => exact Assignment.mapSorts_apply (X := fun s => (A.obj.carrier s).val.obj U) i.onSort a y
      | there v =>
        exact congrArg (fun b => b.get v) (Assignment.mapSorts_pull (X := fun s => (A.obj.carrier s).val.obj U) i.onSort a vars)
    change Assignment.cons (X := fun s => (A.obj.carrier s).val.obj U) (a y) ((a.pull vars).mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort) ∈ _ ↔
      (a.mapSorts (X := fun s => (A.obj.carrier s).val.obj U) i.onSort).pull
        (Renaming.cons (y.mapSorts i.onSort) (vars.mapSorts i.onSort)) ∈ _
    rw [same]

/-- Retyping is a bijection on positions even when the sort map merges sorts. -/
private theorem tuple_surjective {K L : Type u} (g : K → L) (A : L → ZariskiSheaf B)
    (Γ : List K) (U : (Over B)ᵒᵖ) : Function.Surjective ((renameTuple g A Γ).val.app U) := by
  intro a
  let pre : Assignment (fun k => (A (g k)).val.obj U) Γ := ⟨fun v => a.get (v.mapSorts g)⟩
  refine ⟨pre, ?_⟩
  apply Assignment.ext_mapSorts g
  intro s v
  exact Assignment.mapSorts_apply (X := fun t => (A t).val.obj U) g pre v

/-- API for positive formulas, including sheaf-local disjunction and existential witnesses. -/
private theorem pullback_formula_iff (i : Interpretation S T) (A : Models T B)
    {Γ : List S.signature.SortType} (p : Formula S.signature Γ)
    (U : (Over B)ᵒᵖ) (a : (sheafTuple (A.obj.carrier ∘ i.onSort) Γ).val.obj U) :
    a ∈ ((structurePullback i A).interpretFormula p).carrier.obj U ↔
      (renameTuple i.onSort A.obj.carrier Γ).val.app U a ∈
        (A.obj.interpretFormula (i.translation.formula p)).carrier.obj U := by
  induction p generalizing U with
  | atom p => exact pullback_atomic_iff i A p U a
  | truth => exact ⟨fun _ => SheafPredicate.mem_truth _ _, fun _ => SheafPredicate.mem_truth _ _⟩
  | falsehood => rfl
  | conj p q hp hq => exact and_congr (hp U a) (hq U a)
  | disj p q hp hq =>
    simp only [Translation.formula_disj, SheafStructure.interpretFormula, SheafPredicate.mem_disj_iff]
    have hs :
        (((structurePullback i A).interpretFormula p).carrier ⊔
          ((structurePullback i A).interpretFormula q).carrier).sieveOfSection a =
        ((A.obj.interpretFormula (i.translation.formula p)).carrier ⊔
          (A.obj.interpretFormula (i.translation.formula q)).carrier).sieveOfSection
            ((renameTuple i.onSort A.obj.carrier _).val.app U a) := by
      ext V g
      have hn := FunctorToTypes.naturality _ _ (renameTuple i.onSort A.obj.carrier _).val g.op a
      change (_ ∨ _) ↔ (_ ∨ _)
      rw [← hn]
      exact or_congr (hp (op V) ((sheafTuple _ _).val.map g.op a))
        (hq (op V) ((sheafTuple _ _).val.map g.op a))
    rw [hs]
  | @ex Γ s p ih =>
    simp only [Translation.formula_ex, SheafStructure.interpretFormula, SheafPredicate.mem_existsAlong_iff]
    have hs :
        (Subfunctor.range
          (((structurePullback i A).interpretFormula p).carrier.ι ≫
            (sheafTupleRename _ (fun v => Var.there (t := s) v)).val)).sieveOfSection a =
        (Subfunctor.range
          ((A.obj.interpretFormula (i.translation.formula p)).carrier.ι ≫
            (sheafTupleRename _ (fun v => Var.there (t := i.onSort s) v)).val)).sieveOfSection
              ((renameTuple i.onSort A.obj.carrier Γ).val.app U a) := by
      ext V g
      constructor
      · rintro ⟨⟨b, hb⟩, he⟩
        refine ⟨⟨(renameTuple i.onSort A.obj.carrier (s :: Γ)).val.app (op V) b,
          (ih (op V) b).mp hb⟩, ?_⟩
        change b.tail = (sheafTuple _ Γ).val.map g.op a at he
        change (b.mapSorts (X := fun t => (A.obj.carrier t).val.obj (op V)) i.onSort).tail =
          (sheafTuple _ (Γ.map i.onSort)).val.map g.op (a.mapSorts (X := fun t => (A.obj.carrier t).val.obj U) i.onSort)
        have ht := congrArg Assignment.tail
          (Assignment.mapSorts_cons (X := fun t => (A.obj.carrier t).val.obj (op V))
            i.onSort b.head b.tail)
        have ht' : (b.mapSorts (X := fun t => (A.obj.carrier t).val.obj (op V)) i.onSort).tail =
            b.tail.mapSorts (X := fun t => (A.obj.carrier t).val.obj (op V)) i.onSort := by
          simpa only [Assignment.cons_head_tail] using ht
        exact ht'.trans ((congrArg
          (fun c => c.mapSorts (X := fun t => (A.obj.carrier t).val.obj (op V)) i.onSort) he).trans
            (FunctorToTypes.naturality _ _ (renameTuple i.onSort A.obj.carrier Γ).val g.op a))
      · rintro ⟨⟨b, hb⟩, he⟩
        obtain ⟨c, rfl⟩ := tuple_surjective i.onSort A.obj.carrier (s :: Γ) (op V) b
        refine ⟨⟨c, (ih (op V) c).mpr hb⟩, ?_⟩
        apply Assignment.ext
        intro t v
        have het := congrArg (fun e => e.get (v.mapSorts i.onSort)) he
        change ((c.mapSorts (X := fun t => (A.obj.carrier t).val.obj (op V)) i.onSort).tail).get
          (v.mapSorts i.onSort) =
          ((sheafTuple A.obj.carrier (Γ.map i.onSort)).val.map g.op
            ((renameTuple i.onSort A.obj.carrier Γ).val.app U a)).get (v.mapSorts i.onSort) at het
        have hn := FunctorToTypes.naturality _ _
          (renameTuple i.onSort A.obj.carrier Γ).val g.op a
        have he' := congrArg (fun e => e.get (v.mapSorts i.onSort)) hn
        exact (Assignment.mapSorts_apply
          (X := fun t => (A.obj.carrier t).val.obj (op V)) i.onSort c (.there v)).symm.trans
            (het.trans (he'.symm.trans
              (Assignment.mapSorts_apply (X := fun t => (A.obj.carrier t).val.obj (op V))
                i.onSort ((sheafTuple (A.obj.carrier ∘ i.onSort) Γ).val.map g.op a) v)))
    rw [hs]

/-- API for equality of predicates from their satisfying section sets. -/
private theorem predicate_ext {C : Type v} [Category.{w} C]
    {J : GrothendieckTopology C} {F : Sheaf J (Type u)} {P Q : SheafPredicate F}
    (h : P.carrier = Q.carrier) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

/-- API reconstructing the actual primitive sheaf structure from all formula memberships. -/
private theorem structure_eq_of_formula_iff
    {C : Type v} [Category.{w} C] {J : GrothendieckTopology C} {sig : Signature.{u}}
    {A D : SheafStructure sig J} (hc : A.carrier = D.carrier)
    (h : ∀ {Γ : List sig.SortType} (p : Formula sig Γ) (U : Cᵒᵖ)
      (a : (sheafTuple A.carrier Γ).val.obj U),
      a ∈ (A.interpretFormula p).carrier.obj U ↔
        cast (congrArg (fun X => (sheafTuple X Γ).val.obj U) hc) a ∈
          (D.interpretFormula p).carrier.obj U) : A = D := by
  rcases A with ⟨X, aTotal, aRel, aDom, aPart, aQuant⟩
  rcases D with ⟨Y, dTotal, dRel, dDom, dPart, dQuant⟩
  cases hc
  let A : SheafStructure sig J := ⟨X, aTotal, aRel, aDom, aPart, aQuant⟩
  let D : SheafStructure sig J := ⟨X, dTotal, dRel, dDom, dPart, dQuant⟩
  have hr : aRel = dRel := by
    funext r
    apply predicate_ext
    ext U a
    exact h (.atom (.rel r (fun v => v))) U a
  have hd : aDom = dDom := by
    funext p
    apply predicate_ext
    ext U a
    exact h (.atom (.domain p (fun v => v))) U a
  have hg (o : Operation sig) (U : Cᵒᵖ)
      (x : (sheafTuple X o.arity.inputs).val.obj U)
      (y : (X o.arity.output).val.obj U) :
      (A.sections U).Graph o x y ↔ (D.sections U).Graph o x y := by
    have hh := h (.atom (.graph o (fun v => .there v) .here)) U
      (Assignment.cons (X := fun s => (X s).val.obj U) y x)
    change _ ∈ (A.interpretAtom (.graph o (fun v => .there v) .here)).carrier.obj U ↔
      _ ∈ (D.interpretAtom (.graph o (fun v => .there v) .here)).carrier.obj U at hh
    rw [SheafStructure.mem_interpretAtom_iff_sections,
      SheafStructure.mem_interpretAtom_iff_sections] at hh
    simpa only [SheafStructure.interpretFormula, SheafStructure.mem_interpretAtom_iff_sections,
      Atomic.holds_graph, Assignment.pull_cons_there, Assignment.pull_id,
      Assignment.cons_here, cast_eq] using hh
  have ht : aTotal = dTotal := by
    funext f
    ext U x
    exact (((D.sections U).graph_total_iff f x _).mp
      ((hg (.total f) U x _).mp (((A.sections U).graph_total_iff f x _).mpr rfl))).symm
  have hq : aQuant = dQuant := by
    funext q
    ext U x
    exact (((D.sections U).graph_quantity_iff q x _).mp
      ((hg (.quantity q) U x _).mp (((A.sections U).graph_quantity_iff q x _).mpr rfl))).symm
  cases hr
  cases hd
  have hp : aPart = dPart := by
    funext p
    ext U x
    have ha := ((A.sections U).graph_partial_iff p x.val _).mpr ⟨x.property, rfl⟩
    obtain ⟨_, he⟩ := ((D.sections U).graph_partial_iff p x.val _).mp
      ((hg (.partialOp p) U x.val _).mp ha)
    exact he.symm
  cases ht
  cases hq
  cases hp
  rfl

/-- Native models regarded as globally split objects of the actual copying fiber. -/
private def constantModel (M : Model T) (B : Scheme.{u}) : Models T B :=
  ⟨constantStructure B M.obj, isZariskiSplit_constant T M,
    fun l => constantStructure_holdsLaw M.obj (T.law l) (M.property l)⟩

/-- Formula comparison with the original native reduct on a constant chart. -/
private theorem pullback_constant (i : Interpretation S T) (M : Model T) (B : Scheme.{u}) :
    structurePullback i (constantModel M B) = constantStructure B (i.pullback.obj M).obj := by
  refine structure_eq_of_formula_iff
    (A := structurePullback i (constantModel M B))
    (D := constantStructure B (i.pullback.obj M).obj) rfl ?_
  intro Γ p U a
  simp only [cast_eq]
  rw [pullback_formula_iff]
  change (renameTuple i.onSort (constantStructure B M.obj).carrier Γ).val.app U a ∈
      ((constantStructure B M.obj).interpretFormula (i.translation.formula p)).carrier.obj U ↔
    a ∈ ((constantStructure B (i.pullback.obj M).obj).interpretFormula p).carrier.obj U
  rw [mem_constantFormula_iff, mem_constantFormula_iff]
  apply forall_congr'
  intro z
  have ht : nativeAssignmentAt M.obj
      ((renameTuple i.onSort (constantStructure B M.obj).carrier Γ).val.app U a) z =
      (nativeAssignmentAt (i.pullback.obj M).obj a z).mapSorts (X := M.obj.carrier) i.onSort := by
    apply Assignment.ext_mapSorts i.onSort
    intro s v
    rw [Assignment.mapSorts_apply]
    exact congrArg
      (fun b : LocallyConstant U.unop.left (M.obj.carrier (i.onSort s)) => b z)
      (Assignment.mapSorts_apply
        (X := fun t => LocallyConstant U.unop.left (M.obj.carrier t)) i.onSort a v)
  rw [ht]
  exact (i.pullback_formula_iff M.obj M.property p _).symm

/-- Formula comparison with coefficient restriction, before imposing source model Laws. -/
private theorem pullback_restrict (i : Interpretation S T) (f : B' ⟶ B) (A : Models T B) :
    restrictStructure f (structurePullback i A) =
      structurePullback i ((restrictCopyingCoefficients T f).obj A) := by
  refine structure_eq_of_formula_iff
    (A := restrictStructure f (structurePullback i A))
    (D := structurePullback i ((restrictCopyingCoefficients T f).obj A)) rfl ?_
  intro Γ p U a
  simp only [cast_eq]
  rw [mem_restrictFormula_iff, pullback_formula_iff, pullback_formula_iff]
  exact (mem_restrictFormula_iff f A.obj (i.translation.formula p) U.unop _).symm

/-- API pulling back preserving maps before source model membership is established. -/
private def prePullback (i : Interpretation S T) (B : Scheme.{u}) :
    Models T B ⥤ SheafStructure S.signature (Scheme.zariskiTopology.over B) where
  obj A := structurePullback i A
  map f := {
    onSort := fun s => f.hom.onSort (i.onSort s)
    preservesTotal := by
      intro op
      ext U x
      exact (total_graph i _ op U _).unique
        (graph_map i f (.total op) U (total_graph i _ op U x).exists.choose_spec)
        (total_graph i _ op U _).exists.choose_spec
    preservesRelation := by
      intro r U x hx
      exact predicate_map i f (i.translation.relation r) U hx
    preservesDomain := by
      intro p U x hx
      exact predicate_map i f (i.translation.partialDomain p) U hx
    preservesPartial := by
      intro p
      ext U x
      let x' := (sheafTupleMap (fun s => f.hom.onSort (i.onSort s))
        (S.signature.partialArity p).inputs).val.app U x.val
      have hd := predicate_map i f (i.translation.partialDomain p) U x.property
      exact ((partial_graph i _ p U x').mp hd).unique
        (graph_map i f (.partialOp p) U
          ((partial_graph i _ p U x.val).mp x.property).exists.choose_spec)
        ((partial_graph i _ p U x').mp hd).exists.choose_spec
    preservesQuantity := by
      intro op
      ext U x
      exact (quantity_graph i _ op U _).unique
        (graph_map i f (.quantity op) U (quantity_graph i _ op U x).exists.choose_spec)
        (quantity_graph i _ op U _).exists.choose_spec }
  map_id := fun _ => SheafStructure.Hom.ext rfl
  map_comp := fun _ _ => SheafStructure.Hom.ext rfl

/-- The original cover splits the new structure by the native reduct on each piece. -/
theorem split_on_original_cover (i : Interpretation S T) (A : Models T B)
    (C : Scheme.OpenCover.{u,u} B) (M : ∀ _j : C.I₀, Model T)
    (charts : ∀ j, Nonempty (restrictStructure (C.f j) A.obj ≅ constantStructure (C.X j) (M j).obj)) :
    ∀ j, Nonempty (restrictStructure (C.f j) (structurePullback i A) ≅
      constantStructure (C.X j) ((i.pullback.obj (M j)).obj)) := by
  intro j
  obtain ⟨e⟩ := charts j
  let A' := (restrictCopyingCoefficients T (C.f j)).obj A
  let M' := constantModel (M j) (C.X j)
  let e' : A' ≅ M' := (zariskiCopyingProperty T (C.X j)).isoMk e
  exact ⟨eqToIso (pullback_restrict i (C.f j) A) ≪≫
    (prePullback i (C.X j)).mapIso e' ≪≫ eqToIso (pullback_constant i (M j) (C.X j))⟩

/-- Theorem 4.12 transfers the positive translated Laws from the split charts. -/
theorem pullback_property (i : Interpretation S T) (A : Models T B) :
    zariskiCopyingProperty S B (structurePullback i A) := by
  constructor
  · obtain ⟨C, split⟩ := A.property.1
    choose M charts using split
    exact ⟨C, fun j => ⟨i.pullback.obj (M j), split_on_original_cover i A C M charts j⟩⟩
  · intro l U a ha
    apply (pullback_formula_iff i A (S.law l).conclusion U a).mpr
    exact derived_law A (i.preserves l) U
      ((pullback_formula_iff i A (S.law l).input U a).mp ha)

/-- Reindex every preserving sheaf morphism, including the noninvertible ones. -/
def pullback (i : Interpretation S T) (B : Scheme.{u}) : Models T B ⥤ Models S B where
  obj A := ⟨structurePullback i A, pullback_property i A⟩
  map f := ObjectProperty.homMk {
    onSort := fun s => f.hom.onSort (i.onSort s)
    preservesTotal := ((prePullback i B).map f).preservesTotal
    preservesRelation := ((prePullback i B).map f).preservesRelation
    preservesDomain := ((prePullback i B).map f).preservesDomain
    preservesPartial := ((prePullback i B).map f).preservesPartial
    preservesQuantity := ((prePullback i B).map f).preservesQuantity }
  map_id := fun _ => ObjectProperty.hom_ext _ (SheafStructure.Hom.ext rfl)
  map_comp := fun _ _ => ObjectProperty.hom_ext _ (SheafStructure.Hom.ext rfl)

/-- API transporting mutually derivable formulas through the original locally split charts. -/
private theorem equivalent_formula (A : Models T B) {Γ : List T.signature.SortType}
    {p q : Formula T.signature Γ} (h : Derivation.Equivalent T p q)
    (U : (Over B)ᵒᵖ) (a : (sheafTuple A.obj.carrier Γ).val.obj U) :
    a ∈ (A.obj.interpretFormula p).carrier.obj U ↔
      a ∈ (A.obj.interpretFormula q).carrier.obj U :=
  ⟨fun ha => derived_law A h.forward.some U ha,
    fun ha => derived_law A h.backward.some U ha⟩

/-- API for the carrier component of equality transport in the actual copying fiber. -/
private theorem model_eqToHom_onSort {A D : Models T B} (h : A = D)
    (s : T.signature.SortType) :
    (eqToHom h).hom.onSort s = eqToHom (congrArg (fun M : Models T B => M.obj.carrier s) h) := by
  cases h
  rfl

/-- Establish the object part of the copying theory unit by interpreting the
derivable identity-formula comparison and cancelling the ordered-context transport. -/
private theorem identity_obj (A : Models S B) :
    (pullback (Interpretation.identity S) B).obj A = A := by
  apply ObjectProperty.FullSubcategory.ext
  refine structure_eq_of_formula_iff
    (A := ((pullback (Interpretation.identity S) B).obj A).obj) (D := A.obj) rfl ?_
  intro Γ p U a
  simp only [cast_eq]
  refine (pullback_formula_iff (Interpretation.identity S) A p U a).trans ?_
  refine (equivalent_formula A (Translation.identityFormula_cast_equivalent p) U _).trans ?_
  rw [Formula.castContext_eq_rename, mem_formula_rename]
  have ht : (a.mapSorts (X := fun t => (A.obj.carrier t).val.obj U) id).pull (Renaming.castContext (List.map_id Γ).symm) = a :=
    Assignment.mapSorts_id_pull a
  rw [tuple_rename_apply, tuple_retype_apply]
  change (a.mapSorts (X := fun t => (A.obj.carrier t).val.obj U) id).pull
    (Renaming.castContext (List.map_id Γ).symm) ∈ (A.obj.interpretFormula p).carrier.obj U ↔
    a ∈ (A.obj.interpretFormula p).carrier.obj U
  rw [ht]

/-- Pullback along the identity copying interpretation is the identity functor. -/
theorem pullback_identity (B : Scheme.{u}) :
    pullback (Interpretation.identity S) B = 𝟭 _ := by
  refine CategoryTheory.Functor.ext identity_obj ?_
  intro A D h
  apply ObjectProperty.hom_ext
  apply SheafStructure.Hom.ext
  funext s
  change h.hom.onSort s = (eqToHom (identity_obj A)).hom.onSort s ≫
    h.hom.onSort s ≫ (eqToHom (identity_obj D).symm).hom.onSort s
  simp only [model_eqToHom_onSort, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Establish the object part of copying pullback composition from the derivable
comparison of composite formulas, aligning the twice-reindexed assignments with their ordered context. -/
private theorem composition_obj (i : Interpretation S T) (j : Interpretation T W)
    (A : Models W B) :
    (pullback j B ⋙ pullback i B).obj A = (pullback (j.comp i) B).obj A := by
  apply ObjectProperty.FullSubcategory.ext
  refine structure_eq_of_formula_iff
    (A := ((pullback j B ⋙ pullback i B).obj A).obj)
    (D := ((pullback (j.comp i) B).obj A).obj) rfl ?_
  intro Γ p U a
  simp only [cast_eq]
  have first := pullback_formula_iff i ((pullback j B).obj A) p U a
  have second := pullback_formula_iff j A (i.translation.formula p) U
    ((renameTuple i.onSort _ Γ).val.app U a)
  have combined := equivalent_formula A (j.translation.comp_formula_equivalent i.translation p) U
    ((renameTuple (j.onSort ∘ i.onSort) A.obj.carrier Γ).val.app U a)
  rw [Formula.castContext_eq_rename, mem_formula_rename] at combined
  have ht : (a.mapSorts (X := fun t => (A.obj.carrier t).val.obj U) (j.onSort ∘ i.onSort)).pull
      (Renaming.castContext (List.map_map (f := i.onSort) (g := j.onSort) (l := Γ))) =
      (a.mapSorts (X := fun t => (A.obj.carrier (j.onSort t)).val.obj U) i.onSort).mapSorts
        (X := fun t => (A.obj.carrier t).val.obj U) j.onSort :=
    Assignment.mapSorts_comp_pull (Y := fun t => (A.obj.carrier t).val.obj U) i.onSort j.onSort a
  change _ ↔ (a.mapSorts (X := fun t => (A.obj.carrier t).val.obj U) (j.onSort ∘ i.onSort)).pull
    (Renaming.castContext (List.map_map (f := i.onSort) (g := j.onSort) (l := Γ))) ∈ _ at combined
  rw [ht] at combined
  exact (first.trans second).trans
    (combined.symm.trans (pullback_formula_iff (j.comp i) A p U a).symm)

/-- Pullback along a composite copying interpretation is the composite of its pullbacks in reverse order. -/
theorem pullback_composition (i : Interpretation S T) (j : Interpretation T W) :
    pullback j B ⋙ pullback i B = pullback (j.comp i) B := by
  refine CategoryTheory.Functor.ext (composition_obj i j) ?_
  intro A D h
  apply ObjectProperty.hom_ext
  apply SheafStructure.Hom.ext
  funext s
  change h.hom.onSort (j.onSort (i.onSort s)) =
    (eqToHom (composition_obj i j A)).hom.onSort s ≫
      h.hom.onSort (j.onSort (i.onSort s)) ≫ (eqToHom (composition_obj i j D).symm).hom.onSort s
  simp only [model_eqToHom_onSort, eqToHom_refl, Category.id_comp]
  exact (Category.comp_id _).symm

/-- Equivalent copying interpretations induce equal pullback functors. -/
theorem pullback_equivalent (i j : Interpretation S T) (h : i.Equivalent j) :
    pullback i B = pullback j B := by
  rcases i with ⟨f, a, atot, aq, ad, ap, ah⟩
  rcases j with ⟨g, b, btot, bq, bd, bp, bh⟩
  obtain ⟨sorts, ht⟩ := h
  change f = g at sorts
  subst g
  let l : Interpretation S T := ⟨f, a, atot, aq, ad, ap, ah⟩
  let r : Interpretation S T := ⟨f, b, btot, bq, bd, bp, bh⟩
  have objects (A : Models T B) : (pullback l B).obj A = (pullback r B).obj A := by
    apply ObjectProperty.FullSubcategory.ext
    refine structure_eq_of_formula_iff
      (A := ((pullback l B).obj A).obj) (D := ((pullback r B).obj A).obj) rfl ?_
    intro Γ p U x
    simp only [cast_eq]
    exact (pullback_formula_iff l A p U x).trans
      ((equivalent_formula A (ht.formula p) U _).trans (pullback_formula_iff r A p U x).symm)
  refine CategoryTheory.Functor.ext objects ?_
  intro M N m
  apply ObjectProperty.hom_ext
  apply SheafStructure.Hom.ext
  funext s
  change m.hom.onSort (f s) = (eqToHom (objects M)).hom.onSort s ≫
    m.hom.onSort (f s) ≫ (eqToHom (objects N).symm).hom.onSort s
  simp only [model_eqToHom_onSort, eqToHom_refl, Category.id_comp]
  exact (Category.comp_id _).symm


/-- The action on equivalence classes of interpretations of Part I. -/
def quotientPullback (i : S ⟶ T) (B : Scheme.{u}) : Models T B ⥤ Models S B :=
  Quotient.liftOn i (fun j => pullback j B) (fun _ _ h => pullback_equivalent _ _ h)

/-- Changing the base scheme commutes with pullback along a copying interpretation. -/
theorem coefficient_square (i : Interpretation S T) (f : B' ⟶ B) :
    pullback i B ⋙ restrictCopyingCoefficients S f =
      restrictCopyingCoefficients T f ⋙ pullback i B' := by
  let objects (A : Models T B) :
      (pullback i B ⋙ restrictCopyingCoefficients S f).obj A =
        (restrictCopyingCoefficients T f ⋙ pullback i B').obj A :=
    ObjectProperty.FullSubcategory.ext (pullback_restrict i f A)
  refine CategoryTheory.Functor.ext objects ?_
  intro M N m
  apply ObjectProperty.hom_ext
  apply SheafStructure.Hom.ext
  funext s
  change (restrictStructureMap f m.hom).onSort (i.onSort s) =
    (eqToHom (objects M)).hom.onSort s ≫ (restrictStructureMap f m.hom).onSort (i.onSort s) ≫
      (eqToHom (objects N).symm).hom.onSort s
  simp only [model_eqToHom_onSort, eqToHom_refl, Category.id_comp]
  exact (Category.comp_id _).symm


/-- Coefficient change and translated evaluation agree by the identity on the carrier sheaves. -/
def interchange (i : Interpretation S T) (f : B' ⟶ B) :
    pullback i B ⋙ restrictCopyingCoefficients S f ≅
      restrictCopyingCoefficients T f ⋙ pullback i B' := eqToIso (coefficient_square i f)

/-- Remove a context-equality pullback up to heterogeneous equality.
This keeps the copying context square independent of the chosen proof that its lists agree. -/
private theorem assignment_context_heq {K : Type u} {Y : K → Type u} {Γ Δ : List K}
    (h : Γ = Δ) (a : Assignment Y Δ) : HEq (a.pull (Renaming.castContext h)) a := by
  subst Δ
  exact heq_of_eq (Assignment.ext fun _ => rfl)

/-- Carry compatible assignments through equal sort maps, allowing their dependent
types to differ before transport. This compares the tuple maps in the copying context square. -/
private theorem assignment_map_heq {K L : Type u} (Y : L → Type u) {Γ : List K}
    {f g : K → L} (e : f = g) (a : Assignment (Y ∘ f) Γ) (b : Assignment (Y ∘ g) Γ)
    (h : HEq a b) : HEq (Assignment.mapSorts (X := Y) f a) (Assignment.mapSorts (X := Y) g b) := by
  subst g
  cases eq_of_heq h
  rfl

/-- Compare assignments reindexed through two factorizations of the same sort map.
The equality of composite maps supplies precisely the context transport used by the copying context square. -/
private theorem assignment_double_map_heq {K L L' N : Type u} (Y : N → Type u) {Γ : List K}
    (f : K → L) (g : L → N) (f' : K → L') (g' : L' → N) (e : g ∘ f = g' ∘ f')
    (a : Assignment (Y ∘ g ∘ f) Γ) (b : Assignment (Y ∘ g' ∘ f') Γ) (h : HEq a b) :
    HEq (Assignment.mapSorts (X := Y) g (Assignment.mapSorts (X := Y ∘ g) f a))
      (Assignment.mapSorts (X := Y) g' (Assignment.mapSorts (X := Y ∘ g') f' b)) := by
  have left := Assignment.mapSorts_comp_pull (Y := Y) f g a
  have right := Assignment.mapSorts_comp_pull (Y := Y) f' g' b
  exact (heq_of_eq left.symm).trans ((assignment_context_heq _ _).trans
    ((assignment_map_heq Y e a b h).trans ((assignment_context_heq _ _).symm.trans (heq_of_eq right))))

/-- Transfer interpreted formula membership across matching context, formula, and
tuple transports. This closes the object comparison for supported copying restrictions. -/
private theorem context_formula_mem {sig : Signature.{u}}
    (A : SheafStructure sig (Scheme.zariskiTopology.over B)) {Γ Δ : List sig.SortType}
    (hΓ : Γ = Δ) {p : Formula sig Γ} {q : Formula sig Δ} (h : HEq p q)
    (Z : (Over B)ᵒᵖ) {a : (sheafTuple A.carrier Γ).val.obj Z} {b : (sheafTuple A.carrier Δ).val.obj Z}
    (t : HEq a b) :
    a ∈ (A.interpretFormula p).carrier.obj Z ↔ b ∈ (A.interpretFormula q).carrier.obj Z := by
  subst Δ
  cases eq_of_heq h
  cases eq_of_heq t
  rfl

/-- Move a sort-indexed morphism through equality of its sort index.
This supplies the morphism part of the supported copying context square after the objects are identified. -/
private theorem context_arrow_cast {K : Type u} {C : Type v} [Category.{w} C]
    {X Y : K → C} (m : (s : K) → X s ⟶ Y s) {s t : K} (e : s = t) :
    m s = eqToHom (congrArg X e) ≫ m t ≫ eqToHom (congrArg Y e.symm) := by
  subst t
  simp

/-- The copying interpretation commutes with a supported restriction of the written
representative. The compatibility here is purely syntax on retained formulas. -/
theorem context_square {P Q : PrimitivePresentation.{u}}
    {U U' : DeclarationContext P} {V V' : DeclarationContext Q}
    (hU : U' ≤ U) (hV : V' ≤ V)
    (i : Interpretation (DeclarationContext.Selected.theory U) (DeclarationContext.Selected.theory V))
    (i' : Interpretation (DeclarationContext.Selected.theory U') (DeclarationContext.Selected.theory V'))
    (sorts : ∀ s, i.onSort ((DeclarationContext.Selected.namesOfLE hU).onSort s) =
      (DeclarationContext.Selected.namesOfLE hV).onSort (i'.onSort s))
    (retained : ∀ {Γ} (p : Formula (DeclarationContext.Selected.signature U') Γ),
      HEq (i.translation.formula ((DeclarationContext.Selected.namesOfLE hU).formula p))
        ((DeclarationContext.Selected.namesOfLE hV).formula (i'.translation.formula p))) :
    pullback i B ⋙ restrictCopyingPresentation hU B =
      restrictCopyingPresentation hV B ⋙ pullback i' B := by
  let n := DeclarationContext.Selected.namesOfLE hU
  let n' := DeclarationContext.Selected.namesOfLE hV
  have es : i.onSort ∘ n.onSort = n'.onSort ∘ i'.onSort := funext sorts
  let F := pullback i B ⋙ restrictCopyingPresentation hU B
  let G := restrictCopyingPresentation hV B ⋙ pullback i' B
  have obj (M : Models (DeclarationContext.Selected.theory V) B) : F.obj M = G.obj M := by
    apply ObjectProperty.FullSubcategory.ext
    let L := (F.obj M).obj
    let N := (G.obj M).obj
    have hc : L.carrier = N.carrier := congrArg (fun j => M.obj.carrier ∘ j) es
    refine structure_eq_of_formula_iff (A := L) (D := N) hc ?_
    intro Γ p Z a
    let b := cast (congrArg (fun X => (sheafTuple X Γ).val.obj Z) hc) a
    have hΓ : (Γ.map n.onSort).map i.onSort = (Γ.map i'.onSort).map n'.onSort :=
      (List.map_map (f := n.onSort) (g := i.onSort) (l := Γ)).trans
        ((congrArg (fun j => Γ.map j) es).trans
          (List.map_map (f := i'.onSort) (g := n'.onSort) (l := Γ)).symm)
    have htuple := assignment_double_map_heq (fun s => (M.obj.carrier s).val.obj Z)
      n.onSort i.onSort i'.onSort n'.onSort es a b (cast_heq _ _).symm
    have left₁ := restrictDeclarations_formula_iff n (structurePullback i M) p Z a
    have left₂ := pullback_formula_iff i M (n.formula p) Z
      ((renameTuple n.onSort (structurePullback i M).carrier Γ).val.app Z a)
    let M' := (restrictCopyingPresentation hV B).obj M
    have right₁ := pullback_formula_iff i' M' p Z b
    have right₂ := restrictDeclarations_formula_iff n' M.obj (i'.translation.formula p) Z
      ((renameTuple i'.onSort M'.obj.carrier Γ).val.app Z b)
    exact (left₁.trans left₂).trans ((context_formula_mem M.obj hΓ (retained p) Z htuple).trans
      (right₁.trans right₂).symm)
  refine CategoryTheory.Functor.ext (F := F) (G := G) obj ?_
  intro M N m
  apply ObjectProperty.hom_ext _
  apply SheafStructure.Hom.ext
  funext s
  change m.hom.onSort (i.onSort (n.onSort s)) = (eqToHom (obj M)).hom.onSort s ≫
    m.hom.onSort (n'.onSort (i'.onSort s)) ≫ (eqToHom (obj N).symm).hom.onSort s
  rw [model_eqToHom_onSort, model_eqToHom_onSort]
  exact context_arrow_cast m.hom.onSort (sorts s)

/-- Arrange the actual copying coefficient functors and quotient theory pullbacks
into strict rows for Setting 7.1; the previously proved coefficient square supplies interchange. -/
private def copyingRows : TheoryRows Scheme.{u}ᵒᵖ Theory.{u}ᵒᵖ where
  coeff T := (copyingCoefficients T.unop).toPseudoFunctor'
  pull R {X Y} i := (quotientPullback i.unop R.unop).toCatHom
  pull_id R X := Cat.ext (pullback_identity (S := X.unop) R.unop)
  pull_comp R {X Y Z} f g := by
    apply Cat.ext
    exact Quotient.inductionOn₂ (motive := fun a b => quotientPullback (a ≫ b) R.unop =
      quotientPullback b R.unop ⋙ quotientPullback a R.unop) g.unop f.unop
      (fun i j => (pullback_composition (B := R.unop) i j).symm)
  square {R S} f {X Y} i := by
    apply Cat.ext
    exact Quotient.inductionOn i.unop (fun j => coefficient_square j f.unop)

/-- Verify the copying coefficient units are natural in theory by using their
strict functor identity laws, enabling the row construction to assemble into a coherent family. -/
private theorem copyingUnitNatural (R : Scheme.{u}ᵒᵖ) : copyingRows.UnitNatural R := by
  apply copyingRows.unitOfTransport R
  intro X
  exact ⟨(copyingCoefficients X.unop).map_id R, rfl⟩

/-- Verify copying coefficient compositors are natural in theory using the strict
composition law of coefficient restriction, supplying the second modification needed for assembly. -/
private theorem copyingCompNatural {R S U : Scheme.{u}ᵒᵖ} (f : R ⟶ S) (g : S ⟶ U) :
    copyingRows.CompNatural f g := by
  apply copyingRows.compOfTransport f g
  intro X
  exact ⟨(copyingCoefficients X.unop).map_comp f g, rfl⟩

/-- The common coherent family recovers the actual copying fibers, actions and comparisons. -/
theorem bundled :
    ∃ F : CoefficientTheoryFamily Scheme.{u}ᵒᵖ Theory.{u},
      (∀ B T, F.fiber B T = Cat.of (Models T B.unop)) ∧
      (∀ B {S T} (i : Interpretation S T),
        HEq (F.theoryPullback B (Theory.ofInterpretation i)) (pullback i B.unop)) ∧
      (∀ {B B'} (f : B' ⟶ B) T, HEq (F.coefficientChange f.op T) (restrictCopyingCoefficients T f)) ∧
      (∀ B T, HEq (F.theoryUnit B T) (eqToIso (pullback_identity (S := T) B.unop).symm)) ∧
      (∀ B {S T W} (i : Interpretation S T) (j : Interpretation T W),
        HEq (F.theoryComposition B (Theory.ofInterpretation i) (Theory.ofInterpretation j))
          (eqToIso (pullback_composition (B := B.unop) i j))) ∧
      (∀ B T, HEq (F.coefficientUnit B T) (eqToIso (restrictCopyingCoefficients_id T B.unop))) ∧
      (∀ {B B' B''} (f : B' ⟶ B) (g : B'' ⟶ B') T,
        HEq (F.coefficientComposition f.op g.op T) (eqToIso (restrictCopyingCoefficients_comp T g f))) ∧
      (∀ {B B'} (f : B' ⟶ B) {S T} (i : Interpretation S T),
        HEq (F.interchange f.op (Theory.ofInterpretation i)) (interchange i f)) := by
  refine ⟨copyingRows.assemble copyingUnitNatural copyingCompNatural, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro R T
    exact heq_of_eq (copyingRows.readUnit copyingUnitNatural copyingCompNatural R T)
  · intro R X Y Z i j
    exact heq_of_eq (copyingRows.readComp copyingUnitNatural copyingCompNatural R
      (Theory.ofInterpretation i) (Theory.ofInterpretation j))
  · intro R T
    exact heq_of_eq ((copyingRows.readCoeffUnit copyingUnitNatural copyingCompNatural R T).trans
      (TheoryRows.natIso_transport ((copyingCoefficients T).map_id R)))
  · intro R S U f g T
    exact heq_of_eq ((copyingRows.readCoeffComp copyingUnitNatural copyingCompNatural f.op g.op T).trans
      (TheoryRows.natIso_transport_symm ((copyingCoefficients T).map_comp f.op g.op)))
  · intro R S f X Y i
    exact heq_of_eq (copyingRows.readInterchange copyingUnitNatural copyingCompNatural
      f.op (Theory.ofInterpretation i))

end CopyingTheory

namespace TensorTheory
open TensorRealization

variable {k R : Type u} [CommRing k] [CommRing R] {S T W : Signature.{u}}

/-- Typed replacement programs over the base ring for total and quantity declarations. -/
structure Substitution (k : Type u) (S T : Signature.{u}) where
  onSort : S.SortType → T.SortType
  total (f : S.Total) : TensorExpression k T (.arguments ((S.totalArity f).inputs.map onSort))
    (.sort (onSort (S.totalArity f).output))
  quantity (q : S.Quantity) : TensorExpression k T (.arguments ((S.quantityArity q).inputs.map onSort))
    (.sort (onSort (S.quantityArity q).output))

/-- Extend the coefficients of the written programs. -/
def Substitution.mapScalars (i : Substitution k S T) (b : k →+* R) : Substitution R S T where
  onSort := i.onSort
  total f := (i.total f).mapScalars b
  quantity q := (i.quantity q).mapScalars b

/-- Translate all expression constructors, including permutations and the two block comparisons. -/
def Substitution.expression (i : Substitution R S T) :
    {X Y : TensorShape S.SortType} → TensorExpression R S X Y →
      TensorExpression R T (X.rename i.onSort) (Y.rename i.onSort)
  | _, _, .id X => .id (X.rename i.onSort)
  | _, _, .zero X Y => .zero (X.rename i.onSort) (Y.rename i.onSort)
  | _, _, .total f => i.total f
  | _, _, .quantity q => i.quantity q
  | _, _, .swap X Y => .swap (X.rename i.onSort) (Y.rename i.onSort)
  | _, _, .assoc X Y Z => .assoc (X.rename i.onSort) (Y.rename i.onSort) (Z.rename i.onSort)
  | _, _, .assocInv X Y Z => .assocInv (X.rename i.onSort) (Y.rename i.onSort) (Z.rename i.onSort)
  | _, _, .leftUnit X => .leftUnit (X.rename i.onSort)
  | _, _, .leftUnitInv X => .leftUnitInv (X.rename i.onSort)
  | _, _, .rightUnit X => .rightUnit (X.rename i.onSort)
  | _, _, .rightUnitInv X => .rightUnitInv (X.rename i.onSort)
  | _, _, .emptyArguments => .emptyArguments
  | _, _, .emptyArgumentsInv => .emptyArgumentsInv
  | _, _, .singleArgument s => .singleArgument (i.onSort s)
  | _, _, .singleArgumentInv s => .singleArgumentInv (i.onSort s)
  | _, _, .permuteArguments e sorts =>
      .permuteArguments (renamePositionEquiv i.onSort e) (renamePositionEquiv_sorts i.onSort e sorts)
  | _, _, .combineArguments e sorts =>
      .combineArguments (renameSumPositionEquiv i.onSort e) (renameSumPositionEquiv_sorts i.onSort e sorts)
  | _, _, .splitArguments e sorts =>
      .splitArguments (renameSumPositionEquiv i.onSort e) (renameSumPositionEquiv_sorts i.onSort e sorts)
  | _, _, .comp p q => .comp (i.expression p) (i.expression q)
  | _, _, .tensor p q => .tensor (i.expression p) (i.expression q)
  | _, _, .add p q => .add (i.expression p) (i.expression q)
  | _, _, .smul r p => .smul r (i.expression p)

/-- The name-only case includes the declaration restriction maps of Part II. -/
def Substitution.ofNames (names : SignatureNames S T) : Substitution k S T where
  onSort := names.onSort
  total f := (TensorExpression.total f : TensorExpression k S _ _).rename names
  quantity q := (TensorExpression.quantity q : TensorExpression k S _ _).rename names

omit [CommRing k] in
/-- Substitution by signature names agrees with primitive renaming on every tensor expression. -/
theorem Substitution.ofNames_expression (names : SignatureNames S T) {X Y : TensorShape S.SortType}
    (e : TensorExpression k S X Y) : (Substitution.ofNames names).expression e = e.rename names := by
  induction e <;> first | rfl | simp only [Substitution.expression, TensorExpression.rename, *]

/-- Compose programs by typed substitution, transporting the two successive list maps. -/
def Substitution.comp (j : Substitution k T W) (i : Substitution k S T) : Substitution k S W where
  onSort := j.onSort ∘ i.onSort
  total f := by simpa only [TensorShape.rename, List.map_map] using j.expression (i.total f)
  quantity q := by simpa only [TensorShape.rename, List.map_map] using j.expression (i.quantity q)

/-- Shape renaming by the identity preserves every declared argument position. -/
private theorem tensorShape_rename_id (X : TensorShape S.SortType) : X.rename id = X := by
  induction X with
  | unit => rfl
  | sort s => rfl
  | arguments Γ => exact congrArg TensorShape.arguments (List.map_id Γ)
  | tensor X Y ihX ihY => exact congrArg₂ TensorShape.tensor ihX ihY

/-- Shape renaming composes according to the actual two list maps. -/
private theorem tensorShape_rename_comp (X : TensorShape S.SortType)
    (f : S.SortType → T.SortType) (g : T.SortType → W.SortType) :
    (X.rename f).rename g = X.rename (g ∘ f) := by
  induction X with
  | unit => rfl
  | sort s => rfl
  | arguments Γ => exact congrArg TensorShape.arguments List.map_map
  | tensor X Y ihX ihY => exact congrArg₂ TensorShape.tensor ihX ihY

/-- Extensional heterogeneous equality of equivalences with explicit endpoint equalities. -/
private theorem tensorEquivHEq {α β α' β' : Type u} {e : α ≃ β} {e' : α' ≃ β'}
    (hα : α = α') (hβ : β = β')
    (h : ∀ x x', HEq x x' → HEq (e x) (e' x')) : HEq e e' := by
  cases hα
  cases hβ
  apply heq_of_eq
  apply Equiv.ext
  intro x
  exact eq_of_heq (h x x HEq.rfl)

/-- A dependent position is determined by its sort and its transported variable. -/
private theorem tensorPositionHEq {Γ Δ : List S.SortType} {s : S.SortType}
    {v : Var Γ s} {w : Var Δ s} (hΓ : Γ = Δ) (h : HEq v w) :
    HEq (⟨s,v⟩ : TensorPosition Γ) (⟨s,w⟩ : TensorPosition Δ) := by
  cases hΓ
  cases h
  rfl

/-- Identity position renaming keeps each occurrence, with its list transport explicit. -/
private theorem tensorPosition_mapEquiv_identity (Γ : List S.SortType) :
    HEq (TensorPosition.mapEquiv id Γ) (Equiv.refl (TensorPosition Γ)) := by
  apply tensorEquivHEq rfl (congrArg TensorPosition (List.map_id Γ))
  intro p p' hp
  cases hp
  rw [TensorPosition.mapEquiv_apply]
  apply tensorPositionHEq (List.map_id Γ)
  have hv := congrFun (congrFun (@Renaming.mapSorts_id_eq_castContext S.SortType Γ) p.1) p.2
  exact (heq_of_eq hv).trans (cast_heq _ _)

/-- Successive position renaming keeps the same occurrence as the composite sort map. -/
private theorem tensorPosition_mapEquiv_composition (Γ : List S.SortType)
    (f : S.SortType → T.SortType) (g : T.SortType → W.SortType) :
    HEq ((TensorPosition.mapEquiv f Γ).trans (TensorPosition.mapEquiv g (Γ.map f)))
      (TensorPosition.mapEquiv (g ∘ f) Γ) := by
  apply tensorEquivHEq rfl (congrArg TensorPosition (List.map_map (l := Γ)))
  intro p p' hp
  cases hp
  simp only [Equiv.trans_apply, TensorPosition.mapEquiv_apply]
  apply tensorPositionHEq (List.map_map (l := Γ))
  have h := Renaming.castContext_mapSorts_twice f g p.2
  exact (cast_heq _ _).symm.trans (heq_of_eq h)

/-- Heterogeneous equality is preserved by the three equivalences defining a renamed routing. -/
private theorem tensorEquivRenameHEq
    {α β γ δ α' β' γ' δ' : Type u}
    {a : α ≃ β} {b : α ≃ γ} {c : γ ≃ δ}
    {a' : α' ≃ β'} {b' : α' ≃ γ'} {c' : γ' ≃ δ'}
    (hα : α = α') (hβ : β = β') (hγ : γ = γ') (hδ : δ = δ')
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') :
    HEq (a.symm.trans (b.trans c)) (a'.symm.trans (b'.trans c')) := by
  cases hα
  cases hβ
  cases hγ
  cases hδ
  cases ha
  cases hb
  cases hc
  rfl

/-- Heterogeneous equality of block reindexing is componentwise. -/
private theorem tensorEquivSumHEq {α β γ δ α' β' γ' δ' : Type u}
    {a : α ≃ β} {b : γ ≃ δ} {a' : α' ≃ β'} {b' : γ' ≃ δ'}
    (hα : α = α') (hβ : β = β') (hγ : γ = γ') (hδ : δ = δ')
    (ha : HEq a a') (hb : HEq b b') : HEq (Equiv.sumCongr a b) (Equiv.sumCongr a' b') := by
  cases hα
  cases hβ
  cases hγ
  cases hδ
  cases ha
  cases hb
  rfl

/-- Cancel identity sort renaming on an ordered routing up to list transport.
Argument occurrences remain distinct, which supplies the permutation case of substitution's unit law. -/
private theorem tensorRenamePosition_identity {Γ Δ : List S.SortType}
    (e : TensorPosition Γ ≃ TensorPosition Δ) : HEq (renamePositionEquiv id e) e := by
  have h := tensorEquivRenameHEq rfl (congrArg TensorPosition (List.map_id Γ)) rfl
    (congrArg TensorPosition (List.map_id Δ))
    (tensorPosition_mapEquiv_identity Γ) (HEq.rfl : HEq e e) (tensorPosition_mapEquiv_identity Δ)
  simpa only [Equiv.refl_symm, Equiv.refl_trans, Equiv.trans_refl] using h

/-- Cancel identity sort renaming on a two-block routing, including the transports
of both input lists. This handles argument combination and splitting in the substitution unit law. -/
private theorem tensorRenameSumPosition_identity {Γ Δ Θ : List S.SortType}
    (e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ) :
    HEq (renameSumPositionEquiv id e) e := by
  have hb := tensorEquivSumHEq rfl (congrArg TensorPosition (List.map_id Γ)) rfl
    (congrArg TensorPosition (List.map_id Δ))
    (tensorPosition_mapEquiv_identity Γ) (tensorPosition_mapEquiv_identity Δ)
  have h := tensorEquivRenameHEq rfl
    (congrArg₂ Sum (congrArg TensorPosition (List.map_id Γ))
      (congrArg TensorPosition (List.map_id Δ))) rfl
    (congrArg TensorPosition (List.map_id Θ)) hb (HEq.rfl : HEq e e)
    (tensorPosition_mapEquiv_identity Θ)
  simpa only [Equiv.sumCongr_refl, Equiv.refl_symm, Equiv.refl_trans,
    Equiv.trans_refl] using h

/-- Align successive sort renamings of an ordered routing with their composite.
The comparison follows positions rather than requiring injectivity of either sort map. -/
private theorem tensorRenamePosition_composition {Γ Δ : List S.SortType}
    (e : TensorPosition Γ ≃ TensorPosition Δ)
    (f : S.SortType → T.SortType) (g : T.SortType → W.SortType) :
    HEq (renamePositionEquiv g (renamePositionEquiv f e))
      (renamePositionEquiv (g ∘ f) e) := by
  have fold : renamePositionEquiv g (renamePositionEquiv f e) =
      ((TensorPosition.mapEquiv f Γ).trans (TensorPosition.mapEquiv g (Γ.map f))).symm.trans
        (e.trans ((TensorPosition.mapEquiv f Δ).trans (TensorPosition.mapEquiv g (Δ.map f)))) := by
    apply Equiv.ext
    intro p
    rfl
  apply (heq_of_eq fold).trans
  exact tensorEquivRenameHEq rfl (congrArg TensorPosition (List.map_map (l := Γ))) rfl
    (congrArg TensorPosition (List.map_map (l := Δ)))
    (tensorPosition_mapEquiv_composition Γ f g) HEq.rfl
    (tensorPosition_mapEquiv_composition Δ f g)

/-- Align successive renamings of a two-block routing with the composite sort map.
Both input blocks are transported separately for the combine and split cases of substitution composition. -/
private theorem tensorRenameSumPosition_composition {Γ Δ Θ : List S.SortType}
    (e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ)
    (f : S.SortType → T.SortType) (g : T.SortType → W.SortType) :
    HEq (renameSumPositionEquiv g (renameSumPositionEquiv f e))
      (renameSumPositionEquiv (g ∘ f) e) := by
  let a := Equiv.sumCongr (TensorPosition.mapEquiv f Γ) (TensorPosition.mapEquiv f Δ)
  let b := Equiv.sumCongr (TensorPosition.mapEquiv g (Γ.map f)) (TensorPosition.mapEquiv g (Δ.map f))
  have fold : renameSumPositionEquiv g (renameSumPositionEquiv f e) =
      (a.trans b).symm.trans
        (e.trans ((TensorPosition.mapEquiv f Θ).trans (TensorPosition.mapEquiv g (Θ.map f)))) := by
    apply Equiv.ext
    intro p
    rfl
  have hb : HEq (a.trans b)
      (Equiv.sumCongr (TensorPosition.mapEquiv (g ∘ f) Γ) (TensorPosition.mapEquiv (g ∘ f) Δ)) := by
    dsimp only [a, b]
    rw [Equiv.sumCongr_trans]
    exact tensorEquivSumHEq rfl (congrArg TensorPosition (List.map_map (l := Γ))) rfl
      (congrArg TensorPosition (List.map_map (l := Δ)))
      (tensorPosition_mapEquiv_composition Γ f g) (tensorPosition_mapEquiv_composition Δ f g)
  apply (heq_of_eq fold).trans
  exact tensorEquivRenameHEq rfl
    (congrArg₂ Sum (congrArg TensorPosition (List.map_map (l := Γ)))
      (congrArg TensorPosition (List.map_map (l := Δ)))) rfl
    (congrArg TensorPosition (List.map_map (l := Θ))) hb HEq.rfl
    (tensorPosition_mapEquiv_composition Θ f g)

omit [CommRing k] in
/-- Unary shape-dependent constructors preserve equality of their shape argument. -/
private theorem tensorExpressionUnaryHEq
    {a b : TensorShape S.SortType → TensorShape S.SortType}
    {F : (X : TensorShape S.SortType) → TensorExpression k S (a X) (b X)}
    {X X' : TensorShape S.SortType} (h : X = X') : HEq (F X) (F X') := by
  cases h
  rfl

omit [CommRing k] in
/-- Two-shape structural constructors preserve equality of both shape arguments. -/
private theorem tensorExpressionBinaryHEq
    {a b : TensorShape S.SortType → TensorShape S.SortType → TensorShape S.SortType}
    {F : (X Y : TensorShape S.SortType) → TensorExpression k S (a X Y) (b X Y)}
    {X Y X' Y' : TensorShape S.SortType} (hX : X = X') (hY : Y = Y') :
    HEq (F X Y) (F X' Y') := by
  cases hX
  cases hY
  rfl

omit [CommRing k] in
/-- Transport a three-shape structural constructor through equal shape arguments.
This handles associators when proving the unit and composition laws for typed substitution. -/
private theorem tensorExpressionTernaryHEq
    {a b : TensorShape S.SortType → TensorShape S.SortType → TensorShape S.SortType → TensorShape S.SortType}
    {F : (X Y Z : TensorShape S.SortType) → TensorExpression k S (a X Y Z) (b X Y Z)}
    {X Y Z X' Y' Z' : TensorShape S.SortType}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') : HEq (F X Y Z) (F X' Y' Z') := by
  cases hX
  cases hY
  cases hZ
  rfl

omit [CommRing k] in
/-- Lift compatible shape and expression transports through sequential composition.
The shared intermediate-shape equality makes this applicable to the dependent substitution inductions. -/
private theorem tensorExpressionCompHEq {X Y Z X' Y' Z' : TensorShape S.SortType}
    {a : TensorExpression k S X Y} {b : TensorExpression k S Y Z}
    {a' : TensorExpression k S X' Y'} {b' : TensorExpression k S Y' Z'}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (ha : HEq a a') (hb : HEq b b') :
    HEq (a.comp b) (a'.comp b') := by
  cases hX; cases hY; cases hZ; cases ha; cases hb; rfl

omit [CommRing k] in
/-- Lift transports of two expressions and all four boundaries through tensoring.
This supplies the parallel-composition case of the typed substitution coherence proofs. -/
private theorem tensorExpressionTensorHEq {X Y Z V X' Y' Z' V' : TensorShape S.SortType}
    {a : TensorExpression k S X Y} {b : TensorExpression k S Z V}
    {a' : TensorExpression k S X' Y'} {b' : TensorExpression k S Z' V'}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hV : V = V')
    (ha : HEq a a') (hb : HEq b b') : HEq (a.tensor b) (a'.tensor b') := by
  cases hX; cases hY; cases hZ; cases hV; cases ha; cases hb; rfl

omit [CommRing k] in
/-- Lift compatible boundary and summand transports through expression addition.
This preserves the additive cases of substitution's unit and composition inductions. -/
private theorem tensorExpressionAddHEq {X Y X' Y' : TensorShape S.SortType}
    {a b : TensorExpression k S X Y} {a' b' : TensorExpression k S X' Y'}
    (hX : X = X') (hY : Y = Y') (ha : HEq a a') (hb : HEq b b') :
    HEq (a.add b) (a'.add b') := by
  cases hX; cases hY; cases ha; cases hb; rfl

omit [CommRing k] in
/-- Lift an expression transport through scalar multiplication with the scalar fixed.
This supplies the scalar case of substitution coherence without imposing algebraic assumptions. -/
private theorem tensorExpressionSmulHEq {X Y X' Y' : TensorShape S.SortType}
    {a : TensorExpression k S X Y} {a' : TensorExpression k S X' Y'}
    (hX : X = X') (hY : Y = Y') (ha : HEq a a') (c : k) :
    HEq (TensorExpression.smul c a) (TensorExpression.smul c a') := by
  cases hX; cases hY; cases ha; rfl

omit [CommRing k] in
/-- Transport a permutation expression along equal ordered lists and a matching routing.
The sort-preservation witnesses are propositions, so no extra equality of those witnesses is required. -/
private theorem tensorExpressionPermuteHEq {Γ Δ Γ' Δ' : List S.SortType}
    {e : TensorPosition Γ ≃ TensorPosition Δ} {e' : TensorPosition Γ' ≃ TensorPosition Δ'}
    {p : ∀ i, i.1 = (e i).1} {p' : ∀ i, i.1 = (e' i).1}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (h : HEq e e') :
    HEq (TensorExpression.permuteArguments (R := k) (sig := S) e p)
      (TensorExpression.permuteArguments (R := k) (sig := S) e' p') := by
  cases hΓ; cases hΔ; cases h; rfl

omit [CommRing k] in
/-- Transport argument combination along equal input blocks, output lists, and routings.
This isolates dependent casts from the ordered-arity substitution coherence proofs. -/
private theorem tensorExpressionCombineHEq {Γ Δ Θ Γ' Δ' Θ' : List S.SortType}
    {e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ}
    {e' : TensorPosition Γ' ⊕ TensorPosition Δ' ≃ TensorPosition Θ'}
    {p : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e i).1}
    {p' : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e' i).1}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (hΘ : Θ = Θ') (h : HEq e e') :
    HEq (TensorExpression.combineArguments (R := k) (sig := S) e p)
      (TensorExpression.combineArguments (R := k) (sig := S) e' p') := by
  cases hΓ; cases hΔ; cases hΘ; cases h; rfl

omit [CommRing k] in
/-- Transport argument splitting along equal block lists and a matching routing.
This provides the inverse-routing case of the ordered-arity substitution coherence proofs. -/
private theorem tensorExpressionSplitHEq {Γ Δ Θ Γ' Δ' Θ' : List S.SortType}
    {e : TensorPosition Γ ⊕ TensorPosition Δ ≃ TensorPosition Θ}
    {e' : TensorPosition Γ' ⊕ TensorPosition Δ' ≃ TensorPosition Θ'}
    {p : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e i).1}
    {p' : ∀ i, Sum.elim Sigma.fst Sigma.fst i = (e' i).1}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (hΘ : Θ = Θ') (h : HEq e e') :
    HEq (TensorExpression.splitArguments (R := k) (sig := S) e p)
      (TensorExpression.splitArguments (R := k) (sig := S) e' p') := by
  cases hΓ; cases hΔ; cases hΘ; cases h; rfl

omit [CommRing k] in
/-- The identity substitution fixes each tensor expression up to transport of its shapes. -/
theorem substitution_expression_identity {X Y : TensorShape S.SortType}
    (e : TensorExpression k S X Y) :
    HEq ((Substitution.ofNames (SignatureNames.identity S) : Substitution k S S).expression e) e := by
  induction e with
  | id X => exact tensorExpressionUnaryHEq (F := @TensorExpression.id k S) (tensorShape_rename_id X)
  | zero X Y => exact tensorExpressionBinaryHEq (F := @TensorExpression.zero k S) (tensorShape_rename_id X) (tensorShape_rename_id Y)
  | total f =>
      simp only [Substitution.expression, Substitution.ofNames, TensorExpression.rename,
      SignatureNames.identity, cast_heq_iff_heq]
      rfl
  | quantity q =>
      simp only [Substitution.expression, Substitution.ofNames, TensorExpression.rename,
      SignatureNames.identity, cast_heq_iff_heq]
      rfl
  | swap X Y => exact tensorExpressionBinaryHEq (F := @TensorExpression.swap k S) (tensorShape_rename_id X) (tensorShape_rename_id Y)
  | assoc X Y Z => exact tensorExpressionTernaryHEq (F := @TensorExpression.assoc k S) (tensorShape_rename_id X) (tensorShape_rename_id Y) (tensorShape_rename_id Z)
  | assocInv X Y Z => exact tensorExpressionTernaryHEq (F := @TensorExpression.assocInv k S) (tensorShape_rename_id X) (tensorShape_rename_id Y) (tensorShape_rename_id Z)
  | leftUnit X => exact tensorExpressionUnaryHEq (F := @TensorExpression.leftUnit k S) (tensorShape_rename_id X)
  | leftUnitInv X => exact tensorExpressionUnaryHEq (F := @TensorExpression.leftUnitInv k S) (tensorShape_rename_id X)
  | rightUnit X => exact tensorExpressionUnaryHEq (F := @TensorExpression.rightUnit k S) (tensorShape_rename_id X)
  | rightUnitInv X => exact tensorExpressionUnaryHEq (F := @TensorExpression.rightUnitInv k S) (tensorShape_rename_id X)
  | emptyArguments => rfl
  | emptyArgumentsInv => rfl
  | singleArgument s => rfl
  | singleArgumentInv s => rfl
  | permuteArguments e p => exact tensorExpressionPermuteHEq (List.map_id _) (List.map_id _) (tensorRenamePosition_identity e)
  | combineArguments e p => exact tensorExpressionCombineHEq (List.map_id _) (List.map_id _) (List.map_id _) (tensorRenameSumPosition_identity e)
  | splitArguments e p => exact tensorExpressionSplitHEq (List.map_id _) (List.map_id _) (List.map_id _) (tensorRenameSumPosition_identity e)
  | comp a b ha hb => exact tensorExpressionCompHEq (tensorShape_rename_id _) (tensorShape_rename_id _) (tensorShape_rename_id _) ha hb
  | tensor a b ha hb => exact tensorExpressionTensorHEq (tensorShape_rename_id _) (tensorShape_rename_id _) (tensorShape_rename_id _) (tensorShape_rename_id _) ha hb
  | add a b ha hb => exact tensorExpressionAddHEq (tensorShape_rename_id _) (tensorShape_rename_id _) ha hb
  | smul c a ha => exact tensorExpressionSmulHEq (tensorShape_rename_id _) (tensorShape_rename_id _) ha c

omit [CommRing k] in
/-- Successive substitutions agree with the composite substitution up to transport of shapes. -/
theorem substitution_expression_comp (i : Substitution k S T) (j : Substitution k T W)
    {X Y : TensorShape S.SortType} (e : TensorExpression k S X Y) :
    HEq (j.expression (i.expression e)) ((j.comp i).expression e) := by
  induction e with
  | id X => exact tensorExpressionUnaryHEq (F := @TensorExpression.id k W) (tensorShape_rename_comp X i.onSort j.onSort)
  | zero X Y => exact tensorExpressionBinaryHEq (F := @TensorExpression.zero k W) (tensorShape_rename_comp X i.onSort j.onSort) (tensorShape_rename_comp Y i.onSort j.onSort)
  | total f => simp only [Substitution.expression, Substitution.comp, eq_mp_eq_cast, heq_cast_iff_heq]; rfl
  | quantity q => simp only [Substitution.expression, Substitution.comp, eq_mp_eq_cast, heq_cast_iff_heq]; rfl
  | swap X Y => exact tensorExpressionBinaryHEq (F := @TensorExpression.swap k W) (tensorShape_rename_comp X i.onSort j.onSort) (tensorShape_rename_comp Y i.onSort j.onSort)
  | assoc X Y Z => exact tensorExpressionTernaryHEq (F := @TensorExpression.assoc k W) (tensorShape_rename_comp X i.onSort j.onSort) (tensorShape_rename_comp Y i.onSort j.onSort) (tensorShape_rename_comp Z i.onSort j.onSort)
  | assocInv X Y Z => exact tensorExpressionTernaryHEq (F := @TensorExpression.assocInv k W) (tensorShape_rename_comp X i.onSort j.onSort) (tensorShape_rename_comp Y i.onSort j.onSort) (tensorShape_rename_comp Z i.onSort j.onSort)
  | leftUnit X => exact tensorExpressionUnaryHEq (F := @TensorExpression.leftUnit k W) (tensorShape_rename_comp X i.onSort j.onSort)
  | leftUnitInv X => exact tensorExpressionUnaryHEq (F := @TensorExpression.leftUnitInv k W) (tensorShape_rename_comp X i.onSort j.onSort)
  | rightUnit X => exact tensorExpressionUnaryHEq (F := @TensorExpression.rightUnit k W) (tensorShape_rename_comp X i.onSort j.onSort)
  | rightUnitInv X => exact tensorExpressionUnaryHEq (F := @TensorExpression.rightUnitInv k W) (tensorShape_rename_comp X i.onSort j.onSort)
  | emptyArguments => rfl
  | emptyArgumentsInv => rfl
  | singleArgument s => rfl
  | singleArgumentInv s => rfl
  | permuteArguments e p => exact tensorExpressionPermuteHEq List.map_map List.map_map (tensorRenamePosition_composition e i.onSort j.onSort)
  | combineArguments e p => exact tensorExpressionCombineHEq List.map_map List.map_map List.map_map (tensorRenameSumPosition_composition e i.onSort j.onSort)
  | splitArguments e p => exact tensorExpressionSplitHEq List.map_map List.map_map List.map_map (tensorRenameSumPosition_composition e i.onSort j.onSort)
  | comp a b ha hb => exact tensorExpressionCompHEq (tensorShape_rename_comp _ i.onSort j.onSort) (tensorShape_rename_comp _ i.onSort j.onSort) (tensorShape_rename_comp _ i.onSort j.onSort) ha hb
  | tensor a b ha hb => exact tensorExpressionTensorHEq (tensorShape_rename_comp _ i.onSort j.onSort) (tensorShape_rename_comp _ i.onSort j.onSort) (tensorShape_rename_comp _ i.onSort j.onSort) (tensorShape_rename_comp _ i.onSort j.onSort) ha hb
  | add a b ha hb => exact tensorExpressionAddHEq (tensorShape_rename_comp _ i.onSort j.onSort) (tensorShape_rename_comp _ i.onSort j.onSort) ha hb
  | smul c a ha => exact tensorExpressionSmulHEq (tensorShape_rename_comp _ i.onSort j.onSort) (tensorShape_rename_comp _ i.onSort j.onSort) ha c

/-- The primitive obtained by evaluating a replacement on the reindexed pure tensor. -/
def operation (A : TensorStructure R T) (f : S.SortType → T.SortType) (a : Arity S.SortType)
    (e : TensorExpression R T (.arguments (a.inputs.map f)) (.sort (f a.output))) :
    TensorOperation R (A.carrier ∘ f) a :=
  ((e.eval A).comp (renamedArgumentsEquiv (S := S) A f a.inputs).toLinearMap).compMultilinearMap
    (PiTensorProduct.tprod R)

/-- The complete typed substitution on the tensor structure, for arbitrary modules. -/
def structurePullback (i : Substitution R S T) (A : TensorStructure R T) : TensorStructure R S where
  carrier := A.carrier ∘ i.onSort
  total f := operation A i.onSort (S.totalArity f) (i.total f)
  quantity q := operation A i.onSort (S.quantityArity q) (i.quantity q)

/-- Show that evaluating a replacement program respects every structure morphism.
Naturality of expression evaluation and position reindexing makes the reduct act on noninvertible maps too. -/
private theorem operation_natural {A B : TensorStructure R T} (h : A ⟶ B)
    (f : S.SortType → T.SortType) (a : Arity S.SortType)
    (e : TensorExpression R T (.arguments (a.inputs.map f)) (.sort (f a.output)))
    (x : ∀ i : TensorPosition a.inputs, A.carrier (f i.1)) :
    h.onSort _ (operation A f a e x) =
      operation B f a e (fun i => h.onSort _ (x i)) := by
  change h.onSort _ (e.eval A (renamedArgumentsEquiv A f a.inputs (PiTensorProduct.tprod R x))) =
    e.eval B (renamedArgumentsEquiv B f a.inputs (PiTensorProduct.tprod R (fun i => h.onSort _ (x i))))
  rw [renamedArgumentsEquiv_tprod, renamedArgumentsEquiv_tprod]
  have he := LinearMap.congr_fun (e.eval_natural h) (PiTensorProduct.tprod R (renameArguments A f a.inputs x))
  change h.onSort _ _ = e.eval B (PiTensorProduct.map (fun i : TensorPosition (a.inputs.map f) => h.onSort i.1) _) at he
  rw [PiTensorProduct.map_tprod] at he
  refine he.trans (congrArg (e.eval B) (congrArg (PiTensorProduct.tprod R) ?_))
  funext i
  obtain ⟨⟨s, v⟩, rfl⟩ := (TensorPosition.mapEquiv f a.inputs).surjective i
  rw [TensorPosition.mapEquiv_apply]
  simp only [renameArguments_mapSorts]

/-- The theory reduct acts on all structure-preserving linear maps. -/
def pullback (i : Substitution R S T) : TensorStructure R T ⥤ TensorStructure R S where
  obj := structurePullback i
  map h := {
    onSort := fun s => h.onSort (i.onSort s)
    preservesTotal := fun f x => operation_natural h i.onSort _ (i.total f) x
    preservesQuantity := fun q x => operation_natural h i.onSort _ (i.quantity q) x }
  map_id _ := TensorStructure.Hom.ext rfl
  map_comp _ _ := TensorStructure.Hom.ext rfl

/-- The tensor-shape comparison exactly reindexes typed positions, also for merged sorts. -/
def shapeEquiv (i : Substitution R S T) (A : TensorStructure R T) :
    (X : TensorShape S.SortType) → X.module (structurePullback i A) ≃ₗ[R] (X.rename i.onSort).module A
  | .unit => LinearEquiv.refl R _
  | .sort _ => LinearEquiv.refl R _
  | .arguments Γ => renamedArgumentsEquiv (S := S) A i.onSort Γ
  | .tensor X Y => TensorProduct.congr (shapeEquiv i A X) (shapeEquiv i A Y)

/-- The operation-free signature records precisely the structural part of a typed program. -/
private def sortsOnly (K : Type u) : Signature.{u} :=
  ⟨K, PEmpty, PEmpty, PEmpty, PEmpty, PEmpty.elim, PEmpty.elim, PEmpty.elim, PEmpty.elim⟩

/-- Embed the operation-free signature through a substitution's sort map.
This lets structural expression cases use the existing name-renaming evaluation API without primitive programs. -/
private def structuralNames (i : Substitution R S T) : SignatureNames (sortsOnly S.SortType) T :=
  ⟨i.onSort, PEmpty.elim, PEmpty.elim, PEmpty.elim, PEmpty.elim,
    (fun v => nomatch v), (fun v => nomatch v), (fun v => nomatch v), (fun v => nomatch v)⟩

/-- Every typed expression, including each side of each written Law, obeys substitution. -/
theorem eval_substitution (i : Substitution R S T) (A : TensorStructure R T)
    {X Y : TensorShape S.SortType} (e : TensorExpression R S X Y) :
    (shapeEquiv i A Y).toLinearMap.comp (e.eval (structurePullback i A)) =
      ((i.expression e).eval A).comp (shapeEquiv i A X).toLinearMap := by
  induction e with
  | id X => simp only [TensorExpression.eval, Substitution.expression, LinearMap.comp_id, LinearMap.id_comp]
  | zero X Y => simp only [TensorExpression.eval, Substitution.expression, LinearMap.comp_zero, LinearMap.zero_comp]
  | total f =>
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    exact PiTensorProduct.lift.tprod _
  | quantity q =>
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    exact PiTensorProduct.lift.tprod _
  | swap X Y => apply TensorProduct.ext'; intro x y; rfl
  | assoc X Y Z => apply TensorProduct.ext_threefold; intro x y z; rfl
  | assocInv X Y Z => apply TensorProduct.ext_threefold'; intro x y z; rfl
  | leftUnit X =>
    apply TensorProduct.ext'
    intro r x
    exact (shapeEquiv i A X).map_smul r x
  | rightUnit X =>
    apply TensorProduct.ext'
    intro x r
    exact (shapeEquiv i A X).map_smul r x
  | leftUnitInv X | rightUnitInv X => apply LinearMap.ext; intro x; rfl
  | emptyArguments => exact TensorExpression.eval_rename A (structuralNames i) .emptyArguments
  | emptyArgumentsInv => exact TensorExpression.eval_rename A (structuralNames i) .emptyArgumentsInv
  | singleArgument s => exact TensorExpression.eval_rename A (structuralNames i) (TensorExpression.singleArgument (sig := sortsOnly S.SortType) s)
  | singleArgumentInv s => exact TensorExpression.eval_rename A (structuralNames i) (TensorExpression.singleArgumentInv (sig := sortsOnly S.SortType) s)
  | permuteArguments e sorts => exact TensorExpression.eval_rename A (structuralNames i) (TensorExpression.permuteArguments (sig := sortsOnly S.SortType) e sorts)
  | combineArguments e sorts => exact TensorExpression.eval_rename A (structuralNames i) (TensorExpression.combineArguments (sig := sortsOnly S.SortType) e sorts)
  | splitArguments e sorts => exact TensorExpression.eval_rename A (structuralNames i) (TensorExpression.splitArguments (sig := sortsOnly S.SortType) e sorts)
  | comp p q hp hq =>
    apply LinearMap.ext
    intro x
    exact (LinearMap.congr_fun hq (p.eval (structurePullback i A) x)).trans
      (congrArg ((i.expression q).eval A) (LinearMap.congr_fun hp x))
  | tensor p q hp hq =>
    apply TensorProduct.ext'
    intro x y
    exact congrArg₂ (TensorProduct.tmul R) (LinearMap.congr_fun hp x) (LinearMap.congr_fun hq y)
  | add p q hp hq =>
    simp only [TensorExpression.eval, Substitution.expression, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  | smul r p hp =>
    simp only [TensorExpression.eval, Substitution.expression, LinearMap.comp_smul, LinearMap.smul_comp, hp]


/-- A presentation of the full-domain tensor mode of Chapter 4. -/
structure Presentation (k : Type u) where
  signature : Signature.{u}
  fullDomain : FullDomainTensorSignature signature
  LawName : Type u
  law : LawName → TensorLaw k signature

/-- The actual full subcategory cut out by all required tensor equations. -/
def modelsProperty (P : Presentation k) (R : Type u) [CommRing R] [Algebra k R] :
    ObjectProperty (TensorStructure R P.signature) :=
  fun A => ∀ l, ((P.law l).mapScalars (algebraMap k R)).holds A

/-- Tensor structures over the coefficient algebra satisfying every Law of the presentation. -/
abbrev Models (P : Presentation k) (R : Type u) [CommRing R] [Algebra k R] :=
  (modelsProperty P R).FullSubcategory

/-- Package a typed pair of programs as its written equation. -/
def equation {k : Type u} {S : Signature.{u}} {X Y : TensorShape S.SortType}
    (e f : TensorExpression k S X Y) : TensorLaw k S := ⟨X, Y, e, f⟩

/-- Replace every primitive in both sides of a written tensor equation. -/
def Substitution.equation (i : Substitution k S T) (l : TensorLaw k S) : TensorLaw k T :=
  TensorTheory.equation (i.expression l.left) (i.expression l.right)

omit [CommRing k] in
/-- Substitution by signature names renames both sides of a tensor Law. -/
theorem Substitution.ofNames_equation (names : SignatureNames S T) (L : TensorLaw k S) :
    (Substitution.ofNames names).equation L = L.rename names := by
  exact congrArg₂ TensorTheory.equation (Substitution.ofNames_expression names L.left)
    (Substitution.ofNames_expression names L.right)

omit [CommRing k] in
/-- Equality of the written Laws is determined by their shapes and their two typed terms. -/
theorem tensorLaw_ext_heq {L M : TensorLaw k S}
    (hX : L.source = M.source) (hY : L.target = M.target)
    (he : HEq L.left M.left) (hf : HEq L.right M.right) : L = M := by
  cases L
  cases M
  cases hX
  cases hY
  cases he
  cases hf
  rfl

omit [CommRing k] in
/-- The identity written substitution fixes every Law, including its shape fields. -/
theorem substitution_equation_identity (L : TensorLaw k S) :
    (Substitution.ofNames (SignatureNames.identity S) : Substitution k S S).equation L = L := by
  exact tensorLaw_ext_heq (tensorShape_rename_id L.source) (tensorShape_rename_id L.target)
    (substitution_expression_identity L.left) (substitution_expression_identity L.right)

omit [CommRing k] in
/-- Equation translation composes with its recorded source/target transports. -/
theorem substitution_equation_comp (i : Substitution k S T) (j : Substitution k T W)
    (L : TensorLaw k S) : j.equation (i.equation L) = (j.comp i).equation L := by
  exact tensorLaw_ext_heq (tensorShape_rename_comp L.source i.onSort j.onSort)
    (tensorShape_rename_comp L.target i.onSort j.onSort)
    (substitution_expression_comp i j L.left) (substitution_expression_comp i j L.right)

/-- Labels on proof nodes distinguish structural rules from named required Laws. -/
inductive TensorRule
  | refl | symm | trans | comp | tensor | add | smul
  | idComp | compId | assoc | swapSwap | assocCancel | assocCancelRev
  | leftCancel | leftCancelRev | rightCancel | rightCancelRev
  | emptyCancel | emptyCancelRev | singleCancel | singleCancelRev
  | addComm | addAssoc | addZero | oneSmul | mulSmul | wiring
  | leftLinearAdd | rightLinearAdd | leftLinearSmul | rightLinearSmul
  | tensorLeftAdd | tensorRightAdd | tensorLeftSmul | tensorRightSmul | interchange
  | swapNaturality | assocNaturality | unitNaturality | smulAdd | addSmul | zeroSmul

/-- A chosen proof records the name of every required Law, and the rule and written
equation of every other node. Intermediate equations survive restriction as data. -/
inductive ProofTree (P : Presentation k) : Type u
  | required (name : P.LawName)
  | leaf (rule : TensorRule) (goal : TensorLaw k P.signature)
  | unary (rule : TensorRule) (goal : TensorLaw k P.signature) (child : ProofTree P)
  | binary (rule : TensorRule) (goal : TensorLaw k P.signature) (left right : ProofTree P)

/-- Replace required leaves by selected target trees and rewrite the programs at each node. -/
def ProofTree.translate {P Q : Presentation k} (laws : P.LawName → ProofTree Q)
    (program : TensorLaw k P.signature → TensorLaw k Q.signature) : ProofTree P → ProofTree Q
  | .required l => laws l
  | .leaf r e => .leaf r (program e)
  | .unary r e d => .unary r (program e) (d.translate laws program)
  | .binary r e d h => .binary r (program e) (d.translate laws program) (h.translate laws program)

/-- Sound structural generators are actual equations between expressions. No external
semantic equality proof is admitted as an inference node. -/
inductive StructuralEquation (k : Type u) [CommRing k] (S : Signature.{u}) :
    TensorRule → TensorLaw k S → Prop
  | idComp (e : TensorExpression k S X Y) : StructuralEquation k S .idComp (equation (.comp (.id _) e) e)
  | compId (e : TensorExpression k S X Y) : StructuralEquation k S .compId (equation (.comp e (.id _)) e)
  | assoc (a : TensorExpression k S X₀ X) (b : TensorExpression k S X Y) (c : TensorExpression k S Y Z) :
      StructuralEquation k S .assoc (equation (.comp (.comp a b) c) (.comp a (.comp b c)))
  | swapSwap X Y : StructuralEquation k S .swapSwap (equation (.comp (.swap X Y) (.swap Y X)) (.id _))
  | assocCancel X Y Z : StructuralEquation k S .assocCancel (equation (.comp (.assoc X Y Z) (.assocInv X Y Z)) (.id _))
  | assocCancelRev X Y Z : StructuralEquation k S .assocCancelRev (equation (.comp (.assocInv X Y Z) (.assoc X Y Z)) (.id _))
  | leftCancel X : StructuralEquation k S .leftCancel (equation (.comp (.leftUnit X) (.leftUnitInv X)) (.id _))
  | leftCancelRev X : StructuralEquation k S .leftCancelRev (equation (.comp (.leftUnitInv X) (.leftUnit X)) (.id _))
  | rightCancel X : StructuralEquation k S .rightCancel (equation (.comp (.rightUnit X) (.rightUnitInv X)) (.id _))
  | rightCancelRev X : StructuralEquation k S .rightCancelRev (equation (.comp (.rightUnitInv X) (.rightUnit X)) (.id _))
  | emptyCancel : StructuralEquation k S .emptyCancel (equation (.comp .emptyArguments .emptyArgumentsInv) (.id _))
  | emptyCancelRev : StructuralEquation k S .emptyCancelRev (equation (.comp .emptyArgumentsInv .emptyArguments) (.id _))
  | singleCancel s : StructuralEquation k S .singleCancel (equation (.comp (.singleArgument s) (.singleArgumentInv s)) (.id _))
  | singleCancelRev s : StructuralEquation k S .singleCancelRev (equation (.comp (.singleArgumentInv s) (.singleArgument s)) (.id _))
  | addComm (e f : TensorExpression k S X Y) : StructuralEquation k S .addComm (equation (.add e f) (.add f e))
  | addAssoc (e f g : TensorExpression k S X Y) :
      StructuralEquation k S .addAssoc (equation (.add (.add e f) g) (.add e (.add f g)))
  | addZero (e : TensorExpression k S X Y) : StructuralEquation k S .addZero (equation (.add e (.zero _ _)) e)
  | oneSmul (e : TensorExpression k S X Y) : StructuralEquation k S .oneSmul (equation (.smul 1 e) e)
  | mulSmul (a b : k) (e : TensorExpression k S X Y) :
      StructuralEquation k S .mulSmul (equation (.smul (a*b) e) (.smul a (.smul b e)))

  | wiring (e f : TensorExpression k S X Y) (h : SameWiring e f) :
      StructuralEquation k S .wiring (equation e f)
  | leftLinearAdd (e f : TensorExpression k S X Y) (g : TensorExpression k S Y Z) :
      StructuralEquation k S .leftLinearAdd (equation (.comp (.add e f) g) (.add (.comp e g) (.comp f g)))
  | rightLinearAdd (e : TensorExpression k S X Y) (f g : TensorExpression k S Y Z) :
      StructuralEquation k S .rightLinearAdd (equation (.comp e (.add f g)) (.add (.comp e f) (.comp e g)))
  | leftLinearSmul (a : k) (e : TensorExpression k S X Y) (f : TensorExpression k S Y Z) :
      StructuralEquation k S .leftLinearSmul (equation (.comp (.smul a e) f) (.smul a (.comp e f)))
  | rightLinearSmul (a : k) (e : TensorExpression k S X Y) (f : TensorExpression k S Y Z) :
      StructuralEquation k S .rightLinearSmul (equation (.comp e (.smul a f)) (.smul a (.comp e f)))
  | tensorLeftAdd (e f : TensorExpression k S X Y) (g : TensorExpression k S X' Y') :
      StructuralEquation k S .tensorLeftAdd (equation (.tensor (.add e f) g) (.add (.tensor e g) (.tensor f g)))
  | tensorRightAdd (e : TensorExpression k S X Y) (f g : TensorExpression k S X' Y') :
      StructuralEquation k S .tensorRightAdd (equation (.tensor e (.add f g)) (.add (.tensor e f) (.tensor e g)))
  | tensorLeftSmul (a : k) (e : TensorExpression k S X Y) (f : TensorExpression k S X' Y') :
      StructuralEquation k S .tensorLeftSmul (equation (.tensor (.smul a e) f) (.smul a (.tensor e f)))
  | tensorRightSmul (a : k) (e : TensorExpression k S X Y) (f : TensorExpression k S X' Y') :
      StructuralEquation k S .tensorRightSmul (equation (.tensor e (.smul a f)) (.smul a (.tensor e f)))
  | interchange (a : TensorExpression k S X Y) (b : TensorExpression k S Y Z)
      (c : TensorExpression k S X' Y') (d : TensorExpression k S Y' Z') :
      StructuralEquation k S .interchange
        (equation (.comp (.tensor a c) (.tensor b d)) (.tensor (.comp a b) (.comp c d)))
  | swapNaturality (a : TensorExpression k S X Y) (b : TensorExpression k S X' Y') :
      StructuralEquation k S .swapNaturality
        (equation (.comp (.tensor a b) (.swap _ _)) (.comp (.swap _ _) (.tensor b a)))
  | assocNaturality (a : TensorExpression k S X Y) (b : TensorExpression k S X' Y')
      (c : TensorExpression k S X'' Y'') :
      StructuralEquation k S .assocNaturality
        (equation (.comp (.tensor (.tensor a b) c) (.assoc _ _ _))
          (.comp (.assoc _ _ _) (.tensor a (.tensor b c))))
  | unitNaturality (a : TensorExpression k S X Y) :
      StructuralEquation k S .unitNaturality (equation (.comp (.tensor (.id .unit) a) (.leftUnit _))
        (.comp (.leftUnit _) a))
  | smulAdd (a : k) (e f : TensorExpression k S X Y) :
      StructuralEquation k S .smulAdd (equation (.smul a (.add e f)) (.add (.smul a e) (.smul a f)))
  | addSmul (a b : k) (e : TensorExpression k S X Y) :
      StructuralEquation k S .addSmul (equation (.smul (a+b) e) (.add (.smul a e) (.smul b e)))
  | zeroSmul (e : TensorExpression k S X Y) :
      StructuralEquation k S .zeroSmul (equation (.smul 0 e) (.zero _ _))

/-- Check the named inference and every input/output equation of the selected tree. -/
inductive Valid (P : Presentation k) : ProofTree P → TensorLaw k P.signature → Prop
  | required (l) : Valid P (.required l) (P.law l)
  | refl (e : TensorExpression k P.signature X Y) : Valid P (.leaf .refl (equation e e)) (equation e e)
  | structural (h : StructuralEquation k P.signature r L) : Valid P (.leaf r L) L
  | symm : Valid P d (equation e f) → Valid P (.unary .symm (equation f e) d) (equation f e)
  | trans : Valid P d (equation e f) → Valid P h (equation f g) →
      Valid P (.binary .trans (equation e g) d h) (equation e g)
  | comp : Valid P d (equation e e') → Valid P h (equation f f') →
      Valid P (.binary .comp (equation (.comp e f) (.comp e' f')) d h) (equation (.comp e f) (.comp e' f'))
  | tensor : Valid P d (equation e e') → Valid P h (equation f f') →
      Valid P (.binary .tensor (equation (.tensor e f) (.tensor e' f')) d h) (equation (.tensor e f) (.tensor e' f'))
  | add : Valid P d (equation e e') → Valid P h (equation f f') →
      Valid P (.binary .add (equation (.add e f) (.add e' f')) d h) (equation (.add e f) (.add e' f'))
  | smul (a : k) : Valid P d (equation e f) →
      Valid P (.unary .smul (equation (.smul a e) (.smul a f)) d) (equation (.smul a e) (.smul a f))

/-- Equation derivations retain their actual syntax independently of the proof that it checks. -/
abbrev Derives (P : Presentation k) {X Y} (e f : TensorExpression k P.signature X Y) :=
  { d : ProofTree P // Valid P d (equation e f) }

/-- The port equivalence underlying type renaming; this does not inspect a model. -/
private def tensorPortsRename (f : S.SortType → T.SortType) :
    (X : TensorShape S.SortType) → Ports X ≃ Ports (X.rename f)
  | .unit => Equiv.refl _
  | .sort _ => Equiv.refl _
  | .arguments Γ => TensorPosition.mapEquiv f Γ
  | .tensor X Y => Equiv.sumCongr (tensorPortsRename f X) (tensorPortsRename f Y)

omit [CommRing k] in
/-- Substitution preserves a computed structural routing. The hypothesis is essential:
a primitive may itself be replaced by a structural program. -/
private theorem wiring_substitution (i : Substitution k S T)
    {X Y : TensorShape S.SortType} (e : TensorExpression k S X Y)
    (w : Ports X ≃ Ports Y) (hw : wiring e = some w) :
    wiring (i.expression e) = some
      ((tensorPortsRename i.onSort X).symm.trans (w.trans (tensorPortsRename i.onSort Y))) := by
  induction e with
  | id X =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring]
      apply congrArg some
      apply Equiv.ext
      intro p
      exact ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
  | zero => cases hw
  | total => cases hw
  | quantity => cases hw
  | swap X Y =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring, tensorPortsRename]
      apply congrArg some
      apply Equiv.ext
      intro p
      cases p with
      | inl p => exact congrArg Sum.inr ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
      | inr p => exact congrArg Sum.inl ((tensorPortsRename i.onSort Y).apply_symm_apply p).symm
  | assoc X Y Z =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring, tensorPortsRename]
      apply congrArg some
      apply Equiv.ext
      intro p
      rcases p with (p | p) | p
      · exact congrArg Sum.inl ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
      · exact congrArg (fun q => Sum.inr (Sum.inl q)) ((tensorPortsRename i.onSort Y).apply_symm_apply p).symm
      · exact congrArg (fun q => Sum.inr (Sum.inr q)) ((tensorPortsRename i.onSort Z).apply_symm_apply p).symm
  | assocInv X Y Z =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring, tensorPortsRename]
      apply congrArg some
      apply Equiv.ext
      intro p
      rcases p with p | (p | p)
      · exact congrArg (fun q => Sum.inl (Sum.inl q)) ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
      · exact congrArg (fun q => Sum.inl (Sum.inr q)) ((tensorPortsRename i.onSort Y).apply_symm_apply p).symm
      · exact congrArg Sum.inr ((tensorPortsRename i.onSort Z).apply_symm_apply p).symm
  | leftUnit X =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring, tensorPortsRename]
      apply congrArg some
      apply Equiv.ext
      intro p
      rcases p with p | p
      · exact PEmpty.elim p
      · exact ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
  | leftUnitInv X =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring, tensorPortsRename]
      apply congrArg some
      apply Equiv.ext
      intro p
      exact congrArg Sum.inr ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
  | rightUnit X =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring, tensorPortsRename]
      apply congrArg some
      apply Equiv.ext
      intro p
      rcases p with p | p
      · exact ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
      · exact PEmpty.elim p
  | rightUnitInv X =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring, tensorPortsRename]
      apply congrArg some
      apply Equiv.ext
      intro p
      exact congrArg Sum.inl ((tensorPortsRename i.onSort X).apply_symm_apply p).symm
  | emptyArguments =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring]
      apply congrArg some
      apply Equiv.ext
      intro p
      exact PEmpty.elim p
  | emptyArgumentsInv =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring]
      apply congrArg some
      apply Equiv.ext
      rintro ⟨_, p⟩
      exact nomatch p
  | singleArgument s =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring]
      apply congrArg some
      apply Equiv.ext
      intro p
      cases p
      rfl
  | singleArgumentInv s =>
      cases Option.some.inj hw
      simp only [Substitution.expression, wiring]
      apply congrArg some
      apply Equiv.ext
      intro p
      exact Subsingleton.elim _ _
  | permuteArguments e sorts =>
      cases Option.some.inj hw
      rfl
  | combineArguments e sorts =>
      cases Option.some.inj hw
      rfl
  | splitArguments e sorts =>
      cases Option.some.inj hw
      apply congrArg some
      apply Equiv.ext
      intro p
      rfl
  | comp a b iha ihb =>
      cases ha : wiring a with
      | none => simp only [wiring, ha] at hw; cases hw
      | some wa =>
          cases hb : wiring b with
          | none => simp only [wiring, ha, hb] at hw; cases hw
          | some wb =>
              have hww : wa.trans wb = w := by
                apply Option.some.inj
                simpa only [wiring, ha, hb] using hw
              subst w
              change (do
                let va ← wiring (i.expression a)
                let vb ← wiring (i.expression b)
                pure (va.trans vb)) = _
              rw [iha wa ha, ihb wb hb]
              apply congrArg some
              apply Equiv.ext
              intro p
              simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  | tensor a b iha ihb =>
      cases ha : wiring a with
      | none => simp only [wiring, ha] at hw; cases hw
      | some wa =>
          cases hb : wiring b with
          | none => simp only [wiring, ha, hb] at hw; cases hw
          | some wb =>
              have hww : Equiv.sumCongr wa wb = w := by
                apply Option.some.inj
                simpa only [wiring, ha, hb] using hw
              subst w
              change (do
                let va ← wiring (i.expression a)
                let vb ← wiring (i.expression b)
                pure (Equiv.sumCongr va vb)) = _
              rw [iha wa ha, ihb wb hb]
              apply congrArg some
              apply Equiv.ext
              intro p
              cases p <;> rfl
  | add => cases hw
  | smul => cases hw

omit [CommRing k] in
/-- Expose when sequential composition has a structural wiring: both factors must
have one. This Boolean criterion supports reflection of wiring under declaration renaming. -/
private theorem wiring_comp_isSome {X Y Z : TensorShape S.SortType}
    (a : TensorExpression k S X Y) (b : TensorExpression k S Y Z) :
    (wiring (.comp a b)).isSome = ((wiring a).isSome && (wiring b).isSome) := by
  cases ha : wiring a <;> cases hb : wiring b <;> simp only [wiring, ha, hb] <;> rfl

omit [CommRing k] in
/-- Expose when a tensor expression has structural wiring: each tensor factor
must have one. This handles the parallel case in the renaming-reflection induction. -/
private theorem wiring_tensor_isSome {X X' Y Y' : TensorShape S.SortType}
    (a : TensorExpression k S X X') (b : TensorExpression k S Y Y') :
    (wiring (.tensor a b)).isSome = ((wiring a).isSome && (wiring b).isSome) := by
  cases ha : wiring a <;> cases hb : wiring b <;> simp only [wiring, ha, hb] <;> rfl

omit [CommRing k] in
/-- Keep the existence of structural wiring unchanged under an arity cast.
This removes the dependent casts attached to renamed primitive operations in the reflection proof. -/
private theorem wiringArityCast_isSome {a b : Arity T.SortType} (h : a = b)
    (e : TensorExpression k T (.arguments a.inputs) (.sort a.output)) :
    (wiring (cast (congrArg (fun c : Arity T.SortType =>
      TensorExpression k T (.arguments c.inputs) (.sort c.output)) h) e)).isSome =
      (wiring e).isSome := by
  cases h
  rfl

omit [CommRing k] in
/-- Show that declaration renaming preserves and reflects the presence of structural
wiring. The proof tracks constructors, so a sort map may identify sorts without losing argument positions. -/
private theorem wiring_isSome_rename (n : SignatureNames S T) {X Y : TensorShape S.SortType}
    (e : TensorExpression k S X Y) : (wiring (e.rename n)).isSome = (wiring e).isSome := by
  induction e with
  | total f =>
      exact wiringArityCast_isSome (T := T) (k := k) (n.totalArity f).symm
        (TensorExpression.total (R := k) (n.onTotal f))
  | quantity q =>
      exact wiringArityCast_isSome (T := T) (k := k) (n.quantityArity q).symm
        (TensorExpression.quantity (R := k) (n.onQuantity q))
  | comp a b ha hb =>
      simp only [TensorExpression.rename, wiring_comp_isSome, ha, hb]
  | tensor a b ha hb =>
      exact (wiring_tensor_isSome (a.rename n) (b.rename n)).trans
        ((congrArg₂ Bool.and ha hb).trans (wiring_tensor_isSome a b).symm)
  | _ => rfl

omit [CommRing k] in
/-- Renaming primitive declarations reflects equality of structural wirings.
Each argument position is preserved, even when the sort map identifies sorts. -/
theorem sameWiring_of_rename (n : SignatureNames S T) {X Y : TensorShape S.SortType}
    {e f : TensorExpression k S X Y} (h : SameWiring (e.rename n) (f.rename n)) :
    SameWiring e f := by
  obtain ⟨w, he, hf⟩ := h
  have reflectRoute (a : TensorExpression k S X Y) (ha : wiring (a.rename n) = some w) :
      ∃ v, wiring a = some v ∧
        (Equiv.equivCongr (tensorPortsRename (S := S) (T := T) n.onSort X)
          (tensorPortsRename (S := S) (T := T) n.onSort Y)) v = w := by
    have hs : (wiring a).isSome :=
      (wiring_isSome_rename n a).symm.trans (congrArg Option.isSome ha)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    have hr := wiring_substitution (Substitution.ofNames n) a v hv
    rw [Substitution.ofNames_expression, ha] at hr
    refine ⟨v, hv, ?_⟩
    exact (Option.some.inj hr).symm
  obtain ⟨v, hv, hvw⟩ := reflectRoute e he
  obtain ⟨u, hu, huw⟩ := reflectRoute f hf
  have vu := (Equiv.equivCongr (tensorPortsRename (S := S) (T := T) n.onSort X)
    (tensorPortsRename (S := S) (T := T) n.onSort Y)).injective (hvw.trans huw.symm)
  exact ⟨v, hv, hu.trans (congrArg some vu.symm)⟩

omit [CommRing k] in
/-- A common computed routing remains common after typed substitution. -/
private theorem sameWiring_substitution (i : Substitution k S T)
    {X Y : TensorShape S.SortType} {e f : TensorExpression k S X Y}
    (h : SameWiring e f) : SameWiring (i.expression e) (i.expression f) := by
  obtain ⟨w, he, hf⟩ := h
  exact ⟨_, wiring_substitution i e w he, wiring_substitution i f w hf⟩

/-- Every structural equation is stable under typed substitution of its programs. -/
theorem structuralEquation_substitution (i : Substitution k S T)
    {r : TensorRule} {L : TensorLaw k S} (h : StructuralEquation k S r L) :
    StructuralEquation k T r (i.equation L) := by
  cases h with
  | idComp e => exact .idComp _
  | compId e => exact .compId _
  | assoc a b c => exact .assoc _ _ _
  | swapSwap X Y => exact .swapSwap _ _
  | assocCancel X Y Z => exact .assocCancel _ _ _
  | assocCancelRev X Y Z => exact .assocCancelRev _ _ _
  | leftCancel X => exact .leftCancel _
  | leftCancelRev X => exact .leftCancelRev _
  | rightCancel X => exact .rightCancel _
  | rightCancelRev X => exact .rightCancelRev _
  | emptyCancel => exact .emptyCancel
  | emptyCancelRev => exact .emptyCancelRev
  | singleCancel s => exact .singleCancel _
  | singleCancelRev s => exact .singleCancelRev _
  | addComm e f => exact .addComm _ _
  | addAssoc e f g => exact .addAssoc _ _ _
  | addZero e => exact .addZero _
  | oneSmul e => exact .oneSmul _
  | mulSmul a b e => exact .mulSmul _ _ _
  | wiring e f he => exact .wiring _ _ (sameWiring_substitution i he)
  | leftLinearAdd e f g => exact .leftLinearAdd _ _ _
  | rightLinearAdd e f g => exact .rightLinearAdd _ _ _
  | leftLinearSmul a e f => exact .leftLinearSmul _ _ _
  | rightLinearSmul a e f => exact .rightLinearSmul _ _ _
  | tensorLeftAdd e f g => exact .tensorLeftAdd _ _ _
  | tensorRightAdd e f g => exact .tensorRightAdd _ _ _
  | tensorLeftSmul a e f => exact .tensorLeftSmul _ _ _
  | tensorRightSmul a e f => exact .tensorRightSmul _ _ _
  | interchange a b c d => exact .interchange _ _ _ _
  | swapNaturality a b => exact .swapNaturality _ _
  | assocNaturality a b c => exact .assocNaturality _ _ _
  | unitNaturality a => exact .unitNaturality _
  | smulAdd a e f => exact .smulAdd _ _ _
  | addSmul a b e => exact .addSmul _ _ _
  | zeroSmul e => exact .zeroSmul _

/-- A selected proof tree remains valid when all required leaves are replaced by
selected proofs of the translated Laws. This preserves the actual tree data. -/
theorem valid_substitution {P Q : Presentation k}
    (i : Substitution k P.signature Q.signature)
    (laws : P.LawName → ProofTree Q)
    (hlaws : ∀ l, Valid Q (laws l) (i.equation (P.law l)))
    {d : ProofTree P} {L : TensorLaw k P.signature} (h : Valid P d L) :
    Valid Q (d.translate laws i.equation) (i.equation L) := by
  induction h with
  | required l => exact hlaws l
  | refl e => exact .refl _
  | structural h => exact .structural (structuralEquation_substitution i h)
  | symm h ih => exact .symm ih
  | trans h h' ih ih' => exact .trans ih ih'
  | comp h h' ih ih' => exact .comp ih ih'
  | tensor h h' ih ih' => exact .tensor ih ih'
  | add h h' ih ih' => exact .add ih ih'
  | smul a h ih => exact .smul a ih

/-- Reflexive, symmetric, and transitive derivations retain their chosen trees. -/
private def tensorDerivesRefl {P : Presentation k} {X Y}
    (e : TensorExpression k P.signature X Y) : Derives P e e :=
  ⟨.leaf .refl (equation e e), .refl e⟩

/-- Reverse a chosen tensor derivation by adding an explicit symmetry node.
Retaining the original subtree provides proof data for symmetric comparison of interpretations. -/
private def tensorDerivesSymm {P : Presentation k} {X Y}
    {e f : TensorExpression k P.signature X Y} (d : Derives P e f) : Derives P f e :=
  ⟨.unary .symm (equation f e) d.val, .symm d.property⟩

/-- Join two chosen tensor derivations with an explicit transitivity node.
This retains both subtrees when composing derivable comparisons of replacement programs. -/
private def tensorDerivesTrans {P : Presentation k} {X Y}
    {e f g : TensorExpression k P.signature X Y}
    (d : Derives P e f) (h : Derives P f g) : Derives P e g :=
  ⟨.binary .trans (equation e g) d.val h.val, .trans d.property h.property⟩

/-- Keep the structural routing of an expression unchanged when mapping its scalars.
This transfers same-wiring soundness to every coefficient algebra used in model semantics. -/
private theorem wiring_mapScalars (b : k →+* R) {X Y : TensorShape S.SortType}
    (e : TensorExpression k S X Y) : wiring (e.mapScalars b) = wiring e := by
  induction e <;> simp_all only [TensorExpression.mapScalars, wiring]

/-- Interpret every structural equation after a scalar map in an arbitrary tensor
structure. This discharges the structural leaves of derivation soundness without assuming presentation Laws. -/
private theorem structural_sound {r l} (h : StructuralEquation k S r l)
    (b : k →+* R) (A : TensorStructure R S) : (l.mapScalars b).holds A := by
  cases h with
  | wiring e f h =>
    obtain ⟨w, he, hf⟩ := h
    exact SameWiring.sound ⟨w, (wiring_mapScalars b e).trans he, (wiring_mapScalars b f).trans hf⟩ A
  | swapNaturality a b' => apply TensorProduct.ext'; intro x y; rfl
  | assocNaturality a b' c => apply TensorProduct.ext_threefold; intro x y z; rfl
  | unitNaturality a =>
    apply TensorProduct.ext'
    intro r x
    exact (map_smul ((a.mapScalars b).eval A) r x).symm
  | interchange a b' c d => exact (TensorProduct.map_comp _ _ _ _).symm
  | swapSwap X Y => exact TensorProduct.comm_comp_comm _ _ _
  | assocCancel X Y Z => exact LinearEquiv.symm_comp _
  | assocCancelRev X Y Z => exact LinearEquiv.comp_symm _
  | leftCancel X => exact LinearEquiv.symm_comp _
  | leftCancelRev X => exact LinearEquiv.comp_symm _
  | rightCancel X => exact LinearEquiv.symm_comp _
  | rightCancelRev X => exact LinearEquiv.comp_symm _
  | emptyCancel => exact TensorExpression.emptyArguments_roundtrip A
  | emptyCancelRev => exact LinearEquiv.symm_comp _
  | singleCancel s => exact LinearEquiv.comp_symm _
  | singleCancelRev s => exact LinearEquiv.symm_comp _
  | idComp e => exact LinearMap.comp_id _
  | compId e => exact LinearMap.id_comp _
  | assoc a b' c => rfl
  | leftLinearAdd e f g => exact LinearMap.comp_add _ _ _
  | rightLinearAdd e f g => exact LinearMap.add_comp _ _ _
  | leftLinearSmul a e f => exact LinearMap.comp_smul _ _ _
  | rightLinearSmul a e f => exact LinearMap.smul_comp _ _ _
  | tensorLeftAdd e f g => exact TensorProduct.map_add_left _ _ _
  | tensorRightAdd e f g => exact TensorProduct.map_add_right _ _ _
  | tensorLeftSmul a e f => exact TensorProduct.map_smul_left _ _ _
  | tensorRightSmul a e f => exact TensorProduct.map_smul_right _ _ _
  | addComm e f => exact add_comm _ _
  | addAssoc e f g => exact add_assoc _ _ _
  | addZero e => exact add_zero _
  | oneSmul e | mulSmul _ _ e | smulAdd _ e _ | addSmul _ _ e | zeroSmul e =>
    simp only [equation, TensorLaw.holds, TensorLaw.mapScalars, TensorExpression.mapScalars,
      TensorExpression.eval, map_one, map_mul, map_add, map_zero, one_smul, mul_smul, smul_add,
      add_smul, zero_smul]

/-- Soundness is a consequence of checking the tree, over every coefficient algebra. -/
theorem Valid.sound {P : Presentation k} {d : ProofTree P} {l : TensorLaw k P.signature}
    (h : Valid P d l) (R : Type u) [CommRing R] [Algebra k R] (A : Models P R) :
    (l.mapScalars (algebraMap k R)).holds A.obj := by
  induction h with
  | required l => exact A.property l
  | refl e => rfl
  | structural h => exact structural_sound h _ A.obj
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | comp _ _ ih jh => exact congrArg₂ (fun a b => LinearMap.comp b a) ih jh
  | tensor _ _ ih jh => exact congrArg₂ TensorProduct.map ih jh
  | add _ _ ih jh => exact congrArg₂ (· + ·) ih jh
  | smul a _ ih => exact congrArg (algebraMap k R a • ·) ih


/-- A theory translation supplies the written replacement programs and discharges the translated Laws. -/
structure Interpretation (P Q : Presentation k) extends Substitution k P.signature Q.signature where
  lawProof (l : P.LawName) : Derives Q (toSubstitution.expression (P.law l).left)
    (toSubstitution.expression (P.law l).right)

/-- Commute written program substitution with mapping coefficients.
This connects a translated Law proof over the ground ring to the replacement evaluated in a coefficient model. -/
private theorem expression_mapScalars (i : Substitution k S T) (b : k →+* R)
    {X Y} (e : TensorExpression k S X Y) :
    (i.mapScalars b).expression (e.mapScalars b) = (i.expression e).mapScalars b := by
  induction e <;> simp_all only [Substitution.expression, Substitution.mapScalars, TensorExpression.mapScalars]

/-- Pull the actual Law objects and every fixed-coefficient linear morphism back. -/
def modelPullback {P Q : Presentation k} (i : Interpretation P Q)
    (R : Type u) [CommRing R] [Algebra k R] : Models Q R ⥤ Models P R :=
  (modelsProperty P R).lift ((modelsProperty Q R).ι ⋙ pullback (i.toSubstitution.mapScalars (algebraMap k R)))
    (by
      intro A l
      let j := i.toSubstitution.mapScalars (algebraMap k R)
      have sound := (i.lawProof l).property.sound R A
      change (((i.toSubstitution.expression (P.law l).left).mapScalars _).eval _) =
        (((i.toSubstitution.expression (P.law l).right).mapScalars _).eval _) at sound
      rw [← expression_mapScalars, ← expression_mapScalars] at sound
      apply LinearMap.ext
      intro x
      apply (shapeEquiv j A.obj (P.law l).target).injective
      exact (LinearMap.congr_fun (eval_substitution j A.obj ((P.law l).left.mapScalars _)) x).trans
        ((LinearMap.congr_fun sound _).trans
          (LinearMap.congr_fun (eval_substitution j A.obj ((P.law l).right.mapScalars _)) x).symm))


/-- Compare tensor reducts using their carrier modules and heterogeneous operation
fields. This avoids requiring definitional agreement of dependent operation types in functor equalities. -/
private theorem structure_ext {A B : TensorStructure R S} (hc : A.carrier = B.carrier)
    (ht : HEq A.total B.total) (hq : HEq A.quantity B.quantity) : A = B := by
  cases A
  cases B
  cases hc
  cases ht
  cases hq
  rfl

/-- A name-only context uses exactly Part II's actual primitive restriction. -/
theorem structurePullback_ofNames (names : SignatureNames S T) (A : TensorStructure R T) :
    structurePullback (Substitution.ofNames names) A = A.restrict names := by
  refine structure_ext ?_ ?_ ?_
  · rfl
  · apply heq_of_eq
    funext f
    apply MultilinearMap.ext
    exact TensorExpression.eval_rename_total_tprod A names f
  · apply heq_of_eq
    funext q
    apply MultilinearMap.ext
    exact TensorExpression.eval_rename_quantity_tprod A names q


/-- Recover equality of structure morphisms after transporting both endpoint structures
from equality of their sort maps. This supplies morphism comparisons for the tensor reduct coherence laws. -/
private theorem hom_heq {A B A' B' : TensorStructure R S} (hA : A = A') (hB : B = B')
    {f : A ⟶ B} {g : A' ⟶ B'} (h : HEq f.onSort g.onSort) : HEq f g := by
  subst A' B'
  exact heq_of_eq (TensorStructure.Hom.ext (eq_of_heq h))

/-- Reindexing tensor arguments by the identity sort map fixes every tuple. -/
theorem renamed_id {K : Type u} (M : K → ModuleCat.{u} R) (a : Arity K)
    (h : ⟨a.inputs.map id, id a.output⟩ = a) (x : ∀ i : TensorPosition a.inputs, M i.1) :
    reindexedTensorArguments id M h x = x := by
  let renamed := fun (i : TensorPosition (a.inputs.map id)) =>
    Var.reindex id (C := fun t => (M t : Type u)) (fun j => x ⟨_,j⟩) i.2
  have move {b : Arity K} (hb : ⟨a.inputs.map id, id a.output⟩ = b) (s) (v : Var b.inputs s) :
      reindexedTensorArguments id M hb x ⟨s,v⟩ =
        renamed ⟨s,Renaming.castContext (congrArg Arity.inputs hb).symm v⟩ := by
    subst b
    rw [RealizationFamilies.reindexedTensorArguments_eq_reindex]
    rfl
  funext ⟨s,v⟩
  rw [move]
  have hv : Renaming.castContext (congrArg Arity.inputs h).symm v = v.mapSorts id := by
    exact (congrFun (congrFun (@Renaming.mapSorts_id_eq_castContext K a.inputs) s) v).symm
  rw [hv]
  exact Var.reindex_mapSorts id _ _

/-- Cancel primitive restriction along identity names on a tensor structure.
The ordered-argument identity calculation gives the object component of the tensor pullback unit law. -/
private theorem restrict_identity_obj (A : TensorStructure R S) :
    A.restrict (SignatureNames.identity S) = A := by
  refine structure_ext ?_ ?_ ?_
  · rfl
  · apply heq_of_eq
    funext f
    apply MultilinearMap.ext
    intro x
    rw [TensorStructure.restrict_total_apply]
    change cast _ (A.total f (reindexedTensorArguments id A.carrier _ x)) = A.total f x
    rw [renamed_id]
    rfl
  · apply heq_of_eq
    funext q
    apply MultilinearMap.ext
    intro x
    rw [TensorStructure.restrict_quantity_apply]
    change cast _ (A.quantity q (reindexedTensorArguments id A.carrier _ x)) = A.quantity q x
    rw [renamed_id]
    rfl

/-- The unit comparison has identity carrier maps. -/
theorem pullback_id : pullback (Substitution.ofNames (k := R) (SignatureNames.identity S)) =
    𝟭 (TensorStructure R S) := by
  have ho (A : TensorStructure R S) :=
    (structurePullback_ofNames (SignatureNames.identity S) A).trans (restrict_identity_obj A)
  exact Functor.hext ho (fun A B f => hom_heq (ho A) (ho B) HEq.rfl)


/-- Express a replacement operation directly as evaluation on a renamed pure tuple.
This is the computational interface used in composition and scalar-extension comparisons of tensor reducts. -/
private theorem operation_apply (A : TensorStructure R T) (f : S.SortType → T.SortType) (a : Arity S.SortType)
    (e : TensorExpression R T (.arguments (a.inputs.map f)) (.sort (f a.output)))
    (x : ∀ i : TensorPosition a.inputs, A.carrier (f i.1)) :
    operation A f a e x = e.eval A (PiTensorProduct.tprod R (renameArguments A f a.inputs x)) := by
  change e.eval A (renamedArgumentsEquiv A f a.inputs _) = _
  exact congrArg (e.eval A) (renamedArgumentsEquiv_tprod (S := S) A f a.inputs x)

/-- Compare evaluation on pure tuples across equal ordered contexts and matching
programs. The positionwise compatibility premise records exactly how each input crosses the context cast. -/
private theorem eval_argument_transport (A : TensorStructure R W) {Γ Δ : List W.SortType}
    (h : Γ = Δ) {s : W.SortType}
    {a : TensorExpression R W (.arguments Γ) (.sort s)}
    {b : TensorExpression R W (.arguments Δ) (.sort s)}
    (hab : HEq a b) (x : ∀ i : TensorPosition Γ, A.carrier i.1) (y : ∀ i : TensorPosition Δ, A.carrier i.1)
    (hw : ∀ t (v : Var Γ t), x ⟨t,v⟩ = y ⟨t, Renaming.castContext h v⟩) :
    a.eval A (PiTensorProduct.tprod R x) = b.eval A (PiTensorProduct.tprod R y) := by
  subst Δ
  cases hab
  exact congrArg (fun z => a.eval A (PiTensorProduct.tprod R z)) (funext fun i => hw i.1 i.2)

/-- Compare nested replacement operations with one composite program on pure tuples.
The heterogeneous program comparison absorbs the list-map transport, allowing arbitrary sort maps. -/
private theorem operation_comp (i : Substitution R S T) (j : Substitution R T W)
    (A : TensorStructure R W) (a : Arity S.SortType)
    (e : TensorExpression R T (.arguments (a.inputs.map i.onSort)) (.sort (i.onSort a.output)))
    (b : TensorExpression R W (.arguments (a.inputs.map (j.onSort ∘ i.onSort))) (.sort (j.onSort (i.onSort a.output))))
    (hb : HEq (j.expression e) b) :
    operation (structurePullback j A) i.onSort a e = operation A (j.onSort ∘ i.onSort) a b := by
  apply MultilinearMap.ext
  intro x
  refine (operation_apply (S := S) (structurePullback j A) i.onSort a e x).trans
    (Eq.trans ?_ (operation_apply (S := S) A (j.onSort ∘ i.onSort) a b x).symm)
  let y := renameArguments (structurePullback j A) i.onSort a.inputs x
  have hs := LinearMap.congr_fun (eval_substitution j A e) (PiTensorProduct.tprod R y)
  change e.eval (structurePullback j A) (PiTensorProduct.tprod R y) =
    (j.expression e).eval A (renamedArgumentsEquiv A j.onSort _ (PiTensorProduct.tprod R y)) at hs
  rw [renamedArgumentsEquiv_tprod (S := T) A j.onSort (a.inputs.map i.onSort) y] at hs
  refine hs.trans (eval_argument_transport A List.map_map hb _ _ ?_)
  intro t v
  let agrees {t} (v : Var ((a.inputs.map i.onSort).map j.onSort) t) :=
    renameArguments A j.onSort _ y ⟨t,v⟩ =
      renameArguments A (j.onSort ∘ i.onSort) _ x ⟨t,Renaming.castContext List.map_map v⟩
  change agrees v
  refine Var.forall_mapSorts j.onSort (P := fun v => agrees v) ?_ v
  intro t' v'
  refine Var.forall_mapSorts i.onSort (P := fun v => agrees (v.mapSorts j.onSort)) ?_ v'
  intro s w
  dsimp only [agrees]
  rw [Renaming.castContext_mapSorts_twice, renameArguments_mapSorts]
  exact (renameArguments_mapSorts (S := S) (structurePullback j A) i.onSort w x).trans
    (renameArguments_mapSorts (S := S) A (j.onSort ∘ i.onSort) w x).symm


omit [CommRing R] in
/-- Expose a substituted primitive program with its input list flattened to the
composite sort map. This provides the transport witness needed by the operation-composition calculation. -/
private theorem expression_comp_program {f : S.SortType → T.SortType} (j : Substitution R T W)
    (a : Arity S.SortType)
    (e : TensorExpression R T (.arguments (a.inputs.map f)) (.sort (f a.output))) :
    HEq (j.expression e)
      (show TensorExpression R W (.arguments (a.inputs.map (j.onSort ∘ f))) (.sort (j.onSort (f a.output)))
       from by simpa only [TensorShape.rename, List.map_map] using j.expression e) := by
  exact (cast_heq _ _).symm

/-- Composite translations evaluate on the same carriers and all their maps. -/
theorem pullback_comp (i : Substitution R S T) (j : Substitution R T W) :
    pullback j ⋙ pullback i = pullback (j.comp i) := by
  have ho (A : TensorStructure R W) : structurePullback i (structurePullback j A) =
      structurePullback (j.comp i) A := by
    refine structure_ext ?_ ?_ ?_
    · rfl
    · exact heq_of_eq (funext fun f => operation_comp i j A _ (i.total f) _
        (expression_comp_program j _ (i.total f)))
    · exact heq_of_eq (funext fun q => operation_comp i j A _ (i.quantity q) _
        (expression_comp_program j _ (i.quantity q)))
  exact Functor.hext ho (fun A B f => hom_heq (ho A) (ho B) HEq.rfl)


/-- Commute evaluation of a replacement operation with scalar extension on arbitrary
modules. Checking unit pure tuples connects expression base change with ordered input reindexing. -/
private theorem operation_extend [Algebra k R] (A : TensorStructure k T) (f : S.SortType → T.SortType)
    (a : Arity S.SortType) (e : TensorExpression k T (.arguments (a.inputs.map f)) (.sort (f a.output))) :
    extendOperation k (A.carrier ∘ f) R (operation A f a e) =
      operation (extendStructure k R A) f a (e.mapScalars (algebraMap k R)) := by
  apply multilinear_ext_unit k (A.carrier ∘ f) R (P := (extendStructure k R A).carrier (f a.output))
  intro x
  refine (extendOperation_unit k (A.carrier ∘ f) R (operation A f a e) x).trans ?_
  let y := renameArguments A f a.inputs x
  have h₁ := congrArg (fun z => (1 : R) ⊗ₜ[k] z) (operation_apply A f a e x)
  have h₂ := operation_apply (extendStructure k R A) f a (e.mapScalars (algebraMap k R))
    (fun n => (1 : R) ⊗ₜ[k] x n)
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  have hy : renameArguments (extendStructure k R A) f a.inputs (fun n => (1 : R) ⊗ₜ[k] x n) =
      fun n => (1 : R) ⊗ₜ[k] y n :=
    RealizationFamilies.reindexedTensorArguments_unit (S := R) f A.carrier (a := a) rfl x
  rw [hy]
  have he := LinearMap.congr_fun (eval_mapScalars_eq_extendShapeMap (R := R) A e)
    (PiTensorProduct.tprod R (fun n => (1 : R) ⊗ₜ[k] y n))
  refine Eq.trans ?_ he.symm
  have hs := extendShapeMap_unit (R := R) A (X := .arguments (a.inputs.map f)) (Y := .sort (f a.output))
    (e.eval A) (PiTensorProduct.tprod k y)
  exact hs.symm.trans (congrArg (extendShapeMap A (X := .arguments (a.inputs.map f))
    (Y := .sort (f a.output)) (e.eval A)) (inputTensorBaseChange_unit_tprod k A.carrier R _ y))


/-- Proposition 4.10 applies before or after typed substitution on arbitrary modules. -/
theorem coefficient_square [Algebra k R] (i : Substitution k S T) :
    pullback i ⋙ extendStructureFunctor k R S =
      extendStructureFunctor k R T ⋙ pullback (i.mapScalars (algebraMap k R)) := by
  have ho (A : TensorStructure k T) : extendStructure k R (structurePullback i A) =
      structurePullback (i.mapScalars (algebraMap k R)) (extendStructure k R A) := by
    refine structure_ext ?_ ?_ ?_
    · rfl
    · exact heq_of_eq (funext fun f => operation_extend A i.onSort _ (i.total f))
    · exact heq_of_eq (funext fun q => operation_extend A i.onSort _ (i.quantity q))
  exact Functor.hext ho (fun A B f => hom_heq (ho A) (ho B) HEq.rfl)


/-- The natural isomorphism commuting scalar extension with tensor substitution. -/
def interchange [Algebra k R] (i : Substitution k S T) :
    pullback i ⋙ extendStructureFunctor k R S ≅
      extendStructureFunctor k R T ⋙ pullback (i.mapScalars (algebraMap k R)) :=
  eqToIso (coefficient_square i)

/-- The square for supported substitutions and selected declaration names.
The hypothesis compares the two written substitutions on retained declarations. -/
theorem context_square {S' T' : Signature.{u}} (i : Substitution R S T) (i' : Substitution R S' T')
    (s : SignatureNames S' S) (t : SignatureNames T' T)
    (retained : i.comp (.ofNames s) = (Substitution.ofNames t).comp i') :
    pullback i ⋙ pullback (.ofNames s) = pullback (.ofNames t) ⋙ pullback i' := by
  rw [pullback_comp, retained, ← pullback_comp]

/-- Identity and composition of permitted interpretations are the identity programs
and actual substitution of their written replacements. -/
def Interpretation.identity (P : Presentation k) : Interpretation P P where
  toSubstitution := .ofNames (SignatureNames.identity _)
  lawProof l := ⟨.required l, by
    change Valid P (.required l)
      ((Substitution.ofNames (SignatureNames.identity P.signature) :
        Substitution k P.signature P.signature).equation (P.law l))
    rw [substitution_equation_identity]
    exact .required l⟩

/-- Compose permitted interpretations by substituting programs and translating the chosen Law proofs. -/
def Interpretation.comp {P Q W : Presentation k} (j : Interpretation Q W) (i : Interpretation P Q) :
    Interpretation P W where
  toSubstitution := j.toSubstitution.comp i.toSubstitution
  lawProof l := ⟨(i.lawProof l).val.translate (fun n => (j.lawProof n).val)
      j.toSubstitution.equation, by
    have h := valid_substitution j.toSubstitution (fun n => (j.lawProof n).val)
      (fun n => (j.lawProof n).property) (i.lawProof l).property
    change Valid W _ (j.toSubstitution.equation (i.toSubstitution.equation (P.law l))) at h
    change Valid W _ ((j.toSubstitution.comp i.toSubstitution).equation (P.law l))
    rw [← substitution_equation_comp i.toSubstitution j.toSubstitution (P.law l)]
    exact h⟩

/-- Two programs are identified when their replacement terms agree by the target
equations, after identifying their sort maps. -/
structure ComparisonWitness {P Q : Presentation k} (i j : Interpretation P Q) where
  sorts : i.onSort = j.onSort
  total (f) : Derives Q (sorts ▸ i.total f) (j.total f)
  quantity (q) : Derives Q (sorts ▸ i.quantity q) (j.quantity q)

/-- Two interpretations are equivalent when their primitive programs have a derivable comparison. -/
def Interpretation.Equivalent {P Q : Presentation k} (i j : Interpretation P Q) : Prop :=
  Nonempty (ComparisonWitness i j)

/-- The comparison of a program with itself uses reflexive primitive derivations. -/
private theorem tensorInterpretationEquivalentRefl {P Q : Presentation k}
    (i : Interpretation P Q) : i.Equivalent i :=
  ⟨⟨rfl, fun f => tensorDerivesRefl (i.total f),
    fun q => tensorDerivesRefl (i.quantity q)⟩⟩

/-- Reversing a comparison reverses each chosen primitive derivation. -/
private theorem tensorInterpretationEquivalentSymm {P Q : Presentation k}
    {i j : Interpretation P Q} (h : i.Equivalent j) : j.Equivalent i := by
  rcases h with ⟨⟨hs, ht, hq⟩⟩
  rcases i with ⟨⟨si, ti, qi⟩, li⟩
  rcases j with ⟨⟨sj, tj, qj⟩, lj⟩
  dsimp only at hs
  cases hs
  exact ⟨⟨rfl, fun f => tensorDerivesSymm (ht f),
    fun q => tensorDerivesSymm (hq q)⟩⟩

/-- Composing comparisons composes their chosen primitive derivations. -/
private theorem tensorInterpretationEquivalentTrans {P Q : Presentation k}
    {i j z : Interpretation P Q} (h : i.Equivalent j) (g : j.Equivalent z) :
    i.Equivalent z := by
  rcases h with ⟨⟨hs, ht, hq⟩⟩
  rcases g with ⟨⟨gs, gt, gq⟩⟩
  rcases i with ⟨⟨si, ti, qi⟩, li⟩
  rcases j with ⟨⟨sj, tj, qj⟩, lj⟩
  rcases z with ⟨⟨sz, tz, qz⟩, lz⟩
  dsimp only at hs gs
  cases hs
  cases gs
  exact ⟨⟨rfl, fun f => tensorDerivesTrans (ht f) (gt f),
    fun q => tensorDerivesTrans (hq q) (gq q)⟩⟩

/-- Transport an equality of terms to a reflexive derivation of the same written equation. -/
private def tensorDerivesOfEq {P : Presentation k} {X Y}
    {e f : TensorExpression k P.signature X Y} (h : e = f) : Derives P e f := by
  subst f
  exact tensorDerivesRefl e

/-- Apply an interpretation to both sides and every node of a selected derivation. -/
private def tensorDerivesSubstitute {P Q : Presentation k} (i : Interpretation P Q)
    {X Y} {e f : TensorExpression k P.signature X Y} (d : Derives P e f) :
    Derives Q (i.toSubstitution.expression e) (i.toSubstitution.expression f) :=
  ⟨d.val.translate (fun l => (i.lawProof l).val) i.toSubstitution.equation,
    valid_substitution i.toSubstitution (fun l => (i.lawProof l).val)
      (fun l => (i.lawProof l).property) d.property⟩

/-- Primitive comparisons extend by the actual congruence inference rules to every
expression. Structural constructors have identical syntax once the sort maps agree. -/
private def tensorExpressionComparison {P Q : Presentation k}
    {i j : Interpretation P Q} (h : ComparisonWitness i j)
    {X Y} (e : TensorExpression k P.signature X Y) :
    Derives Q (h.sorts ▸ i.toSubstitution.expression e) (j.toSubstitution.expression e) := by
  rcases h with ⟨hs, ht, hq⟩
  rcases i with ⟨⟨si, ti, qi⟩, li⟩
  rcases j with ⟨⟨sj, tj, qj⟩, lj⟩
  dsimp only at hs
  cases hs
  induction e with
  | id X => exact tensorDerivesRefl _
  | zero X Y => exact tensorDerivesRefl _
  | total f => exact ht f
  | quantity q => exact hq q
  | swap X Y => exact tensorDerivesRefl _
  | assoc X Y Z => exact tensorDerivesRefl _
  | assocInv X Y Z => exact tensorDerivesRefl _
  | leftUnit X => exact tensorDerivesRefl _
  | leftUnitInv X => exact tensorDerivesRefl _
  | rightUnit X => exact tensorDerivesRefl _
  | rightUnitInv X => exact tensorDerivesRefl _
  | emptyArguments => exact tensorDerivesRefl _
  | emptyArgumentsInv => exact tensorDerivesRefl _
  | singleArgument s => exact tensorDerivesRefl _
  | singleArgumentInv s => exact tensorDerivesRefl _
  | permuteArguments e sorts => exact tensorDerivesRefl _
  | combineArguments e sorts => exact tensorDerivesRefl _
  | splitArguments e sorts => exact tensorDerivesRefl _
  | comp a b iha ihb => exact ⟨.binary .comp (equation _ _) iha.val ihb.val,
      .comp iha.property ihb.property⟩
  | tensor a b iha ihb => exact ⟨.binary .tensor (equation _ _) iha.val ihb.val,
      .tensor iha.property ihb.property⟩
  | add a b iha ihb => exact ⟨.binary .add (equation _ _) iha.val ihb.val,
      .add iha.property ihb.property⟩
  | smul a b ih => exact ⟨.unary .smul (equation _ _) ih.val, .smul a ih.property⟩

/-- Transport a selected derivation along explicit shape and term equalities. -/
private def tensorDerivesTransport {P : Presentation k} {X Y X' Y'}
    {e f : TensorExpression k P.signature X Y} {e' f' : TensorExpression k P.signature X' Y'}
    (hX : X = X') (hY : Y = Y') (he : HEq e e') (hf : HEq f f')
    (d : Derives P e f) : Derives P e' f' := by
  cases hX; cases hY; cases he; cases hf
  exact d

omit [CommRing k] in
/-- Expression translation respects retyping of the input expression. -/
theorem substitution_expression_heq (i : Substitution k S T)
    {X Y X' Y'} {e : TensorExpression k S X Y} {e' : TensorExpression k S X' Y'}
    (hX : X = X') (hY : Y = Y') (he : HEq e e') :
    HEq (i.expression e) (i.expression e') := by
  cases hX; cases hY; cases he; rfl

omit [CommRing k] in
/-- A composite primitive is the translated inner program with only its shape transport. -/
theorem substitution_comp_total_heq (i : Substitution k S T) (j : Substitution k T W)
    (f : S.Total) : HEq ((j.comp i).total f) (j.expression (i.total f)) := by
  simp only [Substitution.comp, eq_mp_eq_cast, cast_heq_iff_heq]
  rfl

omit [CommRing k] in
/-- The quantity program of a composite is the translated inner program up to shape transport. -/
theorem substitution_comp_quantity_heq (i : Substitution k S T) (j : Substitution k T W)
    (q : S.Quantity) : HEq ((j.comp i).quantity q) (j.expression (i.quantity q)) := by
  simp only [Substitution.comp, eq_mp_eq_cast, cast_heq_iff_heq]
  rfl

/-- Preserve derivable comparison when an inner interpretation is replaced by an
equivalent one. Substitution of its comparison trees makes composition descend to quotient theory arrows. -/
private theorem tensorInterpretationCompCongrInner {P Q V : Presentation k}
    (j : Interpretation Q V) {i i' : Interpretation P Q} (h : i.Equivalent i') :
    (j.comp i).Equivalent (j.comp i') := by
  rcases h with ⟨⟨hs, ht, hq⟩⟩
  rcases i with ⟨⟨si, ti, qi⟩, li⟩
  rcases i' with ⟨⟨si', ti', qi'⟩, li'⟩
  dsimp only at hs
  cases hs
  refine ⟨⟨rfl, ?_, ?_⟩⟩
  · intro f
    exact tensorDerivesTransport (by simp only [TensorShape.rename, List.map_map]; rfl) rfl
      (substitution_comp_total_heq _ _ f).symm (substitution_comp_total_heq _ _ f).symm
      (tensorDerivesSubstitute j (ht f))
  · intro q
    exact tensorDerivesTransport (by simp only [TensorShape.rename, List.map_map]; rfl) rfl
      (substitution_comp_quantity_heq _ _ q).symm (substitution_comp_quantity_heq _ _ q).symm
      (tensorDerivesSubstitute j (hq q))

/-- Preserve derivable comparison when the outer interpretation changes within its
class. Comparing every inner replacement expression supplies the congruence needed for quotient composition. -/
private theorem tensorInterpretationCompCongrOuter {P Q V : Presentation k}
    {j j' : Interpretation Q V} (h : j.Equivalent j') (i : Interpretation P Q) :
    (j.comp i).Equivalent (j'.comp i) := by
  rcases h with ⟨⟨hs, ht, hq⟩⟩
  rcases j with ⟨⟨sj, tj, qj⟩, lj⟩
  rcases j' with ⟨⟨sj', tj', qj'⟩, lj'⟩
  dsimp only at hs
  cases hs
  have hw : ComparisonWitness
      ({ toSubstitution := ⟨sj, tj, qj⟩, lawProof := lj } : Interpretation Q V)
      ({ toSubstitution := ⟨sj, tj', qj'⟩, lawProof := lj' } : Interpretation Q V) := ⟨rfl, ht, hq⟩
  refine ⟨⟨rfl, ?_, ?_⟩⟩
  · intro f
    exact tensorDerivesTransport (by simp only [TensorShape.rename, List.map_map]; rfl) rfl
      (substitution_comp_total_heq _ _ f).symm (substitution_comp_total_heq _ _ f).symm
      (tensorExpressionComparison hw (i.total f))
  · intro q
    exact tensorDerivesTransport (by simp only [TensorShape.rename, List.map_map]; rfl) rfl
      (substitution_comp_quantity_heq _ _ q).symm (substitution_comp_quantity_heq _ _ q).symm
      (tensorExpressionComparison hw (i.quantity q))

/-- Combine the inner and outer congruence arguments so composition of tensor
interpretations is well defined on their derivable-comparison quotient. -/
private theorem tensorInterpretationCompCongr {P Q V : Presentation k}
    {i i' : Interpretation P Q} {j j' : Interpretation Q V}
    (h : i.Equivalent i') (g : j.Equivalent j') : (j.comp i).Equivalent (j'.comp i') :=
  tensorInterpretationEquivalentTrans (tensorInterpretationCompCongrInner j h)
    (tensorInterpretationCompCongrOuter g i')

/-- Compare composition with the source identity to the original interpretation.
Transporting the renamed primitive programs supplies the left unit law of the quotient theory category. -/
private theorem tensorInterpretationCompId {P Q : Presentation k} (i : Interpretation P Q) :
    (i.comp (Interpretation.identity P)).Equivalent i := by
  refine ⟨⟨rfl, ?_, ?_⟩⟩
  · intro f
    have he : HEq ((Interpretation.identity P).total f) (TensorExpression.total f : TensorExpression k P.signature _ _) := by
      simp only [Interpretation.identity, Substitution.ofNames, TensorExpression.rename,
        SignatureNames.identity, cast_heq_iff_heq]
      rfl
    have h := substitution_expression_heq i.toSubstitution
      (congrArg TensorShape.arguments (List.map_id (P.signature.totalArity f).inputs)) rfl he
    exact tensorDerivesOfEq (eq_of_heq ((substitution_comp_total_heq _ _ f).trans h))
  · intro q
    have he : HEq ((Interpretation.identity P).quantity q) (TensorExpression.quantity q : TensorExpression k P.signature _ _) := by
      simp only [Interpretation.identity, Substitution.ofNames, TensorExpression.rename,
        SignatureNames.identity, cast_heq_iff_heq]
      rfl
    have h := substitution_expression_heq i.toSubstitution
      (congrArg TensorShape.arguments (List.map_id (P.signature.quantityArity q).inputs)) rfl he
    exact tensorDerivesOfEq (eq_of_heq ((substitution_comp_quantity_heq _ _ q).trans h))

/-- Compare composition with the target identity to the original interpretation.
Expression-level identity substitution supplies the right unit law of the quotient theory category. -/
private theorem tensorInterpretationIdComp {P Q : Presentation k} (i : Interpretation P Q) :
    ((Interpretation.identity Q).comp i).Equivalent i := by
  refine ⟨⟨rfl, ?_, ?_⟩⟩
  · intro f
    exact tensorDerivesOfEq (eq_of_heq ((substitution_comp_total_heq _ _ f).trans
      (substitution_expression_identity (i.total f))))
  · intro q
    exact tensorDerivesOfEq (eq_of_heq ((substitution_comp_quantity_heq _ _ q).trans
      (substitution_expression_identity (i.quantity q))))

/-- Compare the two bracketings of three interpretations through expression
substitution coherence. The resulting derivations establish associativity in the quotient theory category. -/
private theorem tensorInterpretationCompAssoc {P Q V Z : Presentation k}
    (i : Interpretation P Q) (j : Interpretation Q V) (z : Interpretation V Z) :
    (z.comp (j.comp i)).Equivalent ((z.comp j).comp i) := by
  refine ⟨⟨rfl, ?_, ?_⟩⟩
  · intro f
    have h := substitution_expression_heq z.toSubstitution
      (tensorShape_rename_comp (.arguments (P.signature.totalArity f).inputs) i.onSort j.onSort).symm
      rfl (substitution_comp_total_heq i.toSubstitution j.toSubstitution f)
    exact tensorDerivesOfEq (eq_of_heq
      ((substitution_comp_total_heq _ _ f).trans (h.trans
        ((substitution_expression_comp j.toSubstitution z.toSubstitution (i.total f)).trans
          (substitution_comp_total_heq _ _ f).symm))))
  · intro q
    have h := substitution_expression_heq z.toSubstitution
      (tensorShape_rename_comp (.arguments (P.signature.quantityArity q).inputs) i.onSort j.onSort).symm
      rfl (substitution_comp_quantity_heq i.toSubstitution j.toSubstitution q)
    exact tensorDerivesOfEq (eq_of_heq
      ((substitution_comp_quantity_heq _ _ q).trans (h.trans
        ((substitution_expression_comp j.toSubstitution z.toSubstitution (i.quantity q)).trans
          (substitution_comp_quantity_heq _ _ q).symm))))

/-- The setoid of interpretations modulo derivable comparison of their primitive programs. -/
def interpretationSetoid (P Q : Presentation k) : Setoid (Interpretation P Q) where
  r := Interpretation.Equivalent
  iseqv := ⟨tensorInterpretationEquivalentRefl, tensorInterpretationEquivalentSymm,
    tensorInterpretationEquivalentTrans⟩

/-- The small category of tensor presentations and derivably equal typed programs. -/
instance : Category (Presentation k) where
  Hom P Q := Quotient (interpretationSetoid P Q)
  id P := Quotient.mk _ (Interpretation.identity P)
  comp i j := Quotient.map₂ (fun i j => Interpretation.comp j i)
    (fun _ _ h _ _ g => tensorInterpretationCompCongr h g) i j
  id_comp i := Quotient.inductionOn i fun a => Quotient.sound (tensorInterpretationCompId a)
  comp_id i := Quotient.inductionOn i fun a => Quotient.sound (tensorInterpretationIdComp a)
  assoc i j z := Quotient.inductionOn₃ i j z fun a b c =>
    Quotient.sound (tensorInterpretationCompAssoc a b c)

/-- The arrow of tensor presentations represented by a permitted interpretation. -/
def Interpretation.arrow {P Q : Presentation k} (i : Interpretation P Q) : P ⟶ Q :=
  Quotient.mk _ i

/-- Detect equality of functors into a full Law subcategory after forgetting its
property witnesses. This reduces comparisons of model pullbacks to comparisons of their tensor structures. -/
private theorem full_functor_ext {X Y : Type*} [Category* X] [Category* Y] (P : ObjectProperty Y)
    {F G : X ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) : F = G := by
  have lift_eq {H K : X ⥤ Y} (hHK : H = K) (hh : ∀ X, P (H.obj X)) (hk : ∀ X, P (K.obj X)) :
      P.lift H hh = P.lift K hk := by subst K; rfl
  exact lift_eq h (fun x => (F.obj x).property) (fun x => (G.obj x).property)

/-- Equivalent tensor interpretations induce equal functors on models. -/
theorem modelPullback_eq {P Q : Presentation k} (i j : Interpretation P Q) (h : i.Equivalent j)
    (R : Type u) [CommRing R] [Algebra k R] : modelPullback i R = modelPullback j R := by
  obtain ⟨⟨f, t, q⟩, pi⟩ := i
  obtain ⟨⟨g, t', q'⟩, pj⟩ := j
  obtain ⟨⟨sorts, totals, quantities⟩⟩ := h
  change f = g at sorts
  subst g
  apply full_functor_ext
  have ho (M : Models Q R) :
      structurePullback ((Substitution.mk f t q).mapScalars (algebraMap k R)) M.obj =
        structurePullback ((Substitution.mk f t' q').mapScalars (algebraMap k R)) M.obj := by
    refine structure_ext ?_ ?_ ?_
    · rfl
    · apply heq_of_eq
      funext n
      apply MultilinearMap.ext
      intro x
      exact LinearMap.congr_fun ((totals n).property.sound R M) _
    · apply heq_of_eq
      funext n
      apply MultilinearMap.ext
      intro x
      exact LinearMap.congr_fun ((quantities n).property.sound R M) _
  exact Functor.hext ho (fun M N h => hom_heq (ho M) (ho N) HEq.rfl)


/-- Scalar extension on the full Law subcategory uses Proposition 4.10. -/
def coefficientChange (P : Presentation k) {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    Models P A ⥤ Models P B := by
  letI := f.hom.toRingHom.toAlgebra
  exact (modelsProperty P B).lift ((modelsProperty P A).ι ⋙ extendStructureFunctor A B P.signature)
    (by
      intro M l
      have h := tensorLaw_holds_baseChange (R := B) (M.property l)
      have c : (algebraMap A B).comp (algebraMap k A) = algebraMap k B :=
        RingHom.ext (fun x => f.hom.commutes x)
      rw [RealizationFamilies.tensorLaw_mapScalars_comp, c] at h
      exact h)


omit [CommRing k] in
/-- A substitution is determined by its sort map and its total and quantity programs. -/
theorem subst_ext {i j : Substitution k S T} (h : i.onSort = j.onSort)
    (hf : HEq i.total j.total) (hq : HEq i.quantity j.quantity) : i = j := by
  cases i
  cases j
  cases h
  cases hf
  cases hq
  rfl

/-- Changing scalars commutes with the substitution induced by a map of signature names. -/
theorem mapScalars_names (n : SignatureNames S T) (b : k →+* R) :
    (Substitution.ofNames n).mapScalars b = Substitution.ofNames n := by
  refine subst_ext ?_ ?_ ?_
  · rfl
  · exact heq_of_eq (funext fun f => (TensorExpression.rename_mapScalars n b (.total f)).symm)
  · exact heq_of_eq (funext fun q => (TensorExpression.rename_mapScalars n b (.quantity q)).symm)

/-- Changing scalars preserves composition of typed substitutions. -/
theorem mapScalars_comp_subst (i : Substitution k S T) (j : Substitution k T W) (b : k →+* R) :
    (j.comp i).mapScalars b = (j.mapScalars b).comp (i.mapScalars b) := by
  have mapped {Γ Δ : List W.SortType} (h : Γ = Δ) {s}
      {e : TensorExpression k W (.arguments Γ) (.sort s)}
      {e' : TensorExpression k W (.arguments Δ) (.sort s)} (he : HEq e e') :
      HEq (e.mapScalars b) (e'.mapScalars b) := by
    subst Δ
    cases he
    rfl
  have atPrimitive (a : Arity S.SortType) (e : TensorExpression k T (.arguments (a.inputs.map i.onSort)) (.sort (i.onSort a.output))) :=
    (mapped List.map_map (expression_comp_program j a e)).symm.trans
      ((heq_of_eq (expression_mapScalars j b e).symm).trans
        (expression_comp_program (j.mapScalars b) a (e.mapScalars b)))
  refine subst_ext ?_ ?_ ?_
  · rfl
  · exact heq_of_eq (funext fun f => eq_of_heq (atPrimitive _ (i.total f)))
  · exact heq_of_eq (funext fun q => eq_of_heq (atPrimitive _ (i.quantity q)))

/-- Two successive scalar changes act on a substitution by the composite ring homomorphism. -/
theorem mapScalars_tower {R' : Type u} [CommRing R'] (i : Substitution k S T)
    (b : k →+* R) (c : R →+* R') :
    (i.mapScalars b).mapScalars c = i.mapScalars (c.comp b) := by
  refine subst_ext ?_ ?_ ?_
  · rfl
  · exact heq_of_eq (funext fun f => RealizationFamilies.tensorExpression_mapScalars_comp b c (i.total f))
  · exact heq_of_eq (funext fun q => RealizationFamilies.tensorExpression_mapScalars_comp b c (i.quantity q))

/-- The identity tensor interpretation induces the identity functor on models. -/
theorem modelPullback_identity (P : Presentation k) (A : CommAlgCat.{u} k) :
    modelPullback (Interpretation.identity P) A = 𝟭 _ := by
  apply full_functor_ext
  change (modelsProperty P A).ι ⋙ pullback ((Substitution.ofNames _).mapScalars _) = _
  rw [mapScalars_names, pullback_id]
  rfl


/-- Tensor model pullback takes composition of interpretations to composition in reverse order. -/
theorem modelPullback_comp {P Q W : Presentation k} (i : Interpretation P Q) (j : Interpretation Q W)
    (A : CommAlgCat.{u} k) : modelPullback j A ⋙ modelPullback i A = modelPullback (j.comp i) A := by
  apply full_functor_ext
  change (modelsProperty W A).ι ⋙ (pullback (j.toSubstitution.mapScalars _) ⋙
    pullback (i.toSubstitution.mapScalars _)) =
      (modelsProperty W A).ι ⋙ pullback ((j.toSubstitution.comp i.toSubstitution).mapScalars _)
  rw [pullback_comp, mapScalars_comp_subst]


/-- Scalar extension of tensor models commutes with pullback along a permitted interpretation. -/
theorem model_coefficient_square {P Q : Presentation k} (i : Interpretation P Q)
    {A B : CommAlgCat.{u} k} (f : A ⟶ B) : modelPullback i A ⋙ coefficientChange P f =
      coefficientChange Q f ⋙ modelPullback i B := by
  letI := f.hom.toRingHom.toAlgebra
  have c : (algebraMap A B).comp (algebraMap k A) = algebraMap k B :=
    RingHom.ext (fun x => f.hom.commutes x)
  apply full_functor_ext
  change (modelsProperty Q A).ι ⋙ (pullback (i.toSubstitution.mapScalars _) ⋙ extendStructureFunctor A B _) =
    (modelsProperty Q A).ι ⋙ (extendStructureFunctor A B _ ⋙ pullback (i.toSubstitution.mapScalars _))
  rw [coefficient_square, mapScalars_tower, c]


/-- The actual scalar unit at every sort, as an isomorphism of Law models. -/
def modelScalarUnit (P : Presentation k) (A : CommAlgCat.{u} k) :
    coefficientChange P (𝟙 A) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => (modelsProperty P A).isoMk (structureScalarUnit M.obj)) (by
    intro M N h
    exact ObjectProperty.hom_ext _ ((scalarUnitNatIso A P.signature).hom.naturality h.hom))

/-- The actual two-step scalar comparison at every sort, as an isomorphism of Law models. -/
def modelScalarTower (P : Presentation k) {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C) :
    coefficientChange P f ⋙ coefficientChange P g ≅ coefficientChange P (f ≫ g) := by
  letI := f.hom.toRingHom.toAlgebra
  letI := g.hom.toRingHom.toAlgebra
  letI := (f ≫ g).hom.toRingHom.toAlgebra
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact NatIso.ofComponents (fun M => (modelsProperty P C).isoMk
    (structureScalarTower (R := B) (S := C) M.obj)) (by
      intro M N h
      exact ObjectProperty.hom_ext _
        ((scalarTowerNatIso (k := A) (R := B) (S := C) P.signature).hom.naturality h.hom))

/-- The two tower comparisons for three algebra maps agree. -/
private theorem modelScalar_assoc (P : Presentation k) {R S T U : CommAlgCat.{u} k}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U) :
    Functor.whiskerRight (modelScalarTower P f g).hom (coefficientChange P h) ≫
        (modelScalarTower P (f ≫ g) h).hom =
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (coefficientChange P f) (modelScalarTower P g h).hom ≫
          (modelScalarTower P f (g ≫ h)).hom := by
  letI : Algebra R S := f.hom.toRingHom.toAlgebra
  letI : Algebra S T := g.hom.toRingHom.toAlgebra
  letI : Algebra T U := h.hom.toRingHom.toAlgebra
  letI : Algebra R T := (g.hom.toRingHom.comp f.hom.toRingHom).toAlgebra
  letI : Algebra S U := (h.hom.toRingHom.comp g.hom.toRingHom).toAlgebra
  letI : Algebra R U := (h.hom.toRingHom.comp (g.hom.toRingHom.comp f.hom.toRingHom)).toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower S T U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' rfl
  apply NatTrans.ext
  funext A
  apply ObjectProperty.hom_ext
  exact structureScalarTower_three (k := R) (R := S) (S := T) (T := U) A.obj

/-- The first identity algebra map gives the scalar unit comparison. -/
private theorem modelScalar_id_comp (P : Presentation k) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (modelScalarTower P (𝟙 R) f).hom =
      Functor.whiskerRight (modelScalarUnit P R).hom (coefficientChange P f) ≫
        (Functor.leftUnitor _).hom := by
  letI : Algebra R S := f.hom.toRingHom.toAlgebra
  apply NatTrans.ext
  funext A
  apply ObjectProperty.hom_ext
  exact structureScalarTower_leftUnit (k := R) (R := S) A.obj

/-- The second identity algebra map gives the scalar unit comparison. -/
private theorem modelScalar_comp_id (P : Presentation k) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (modelScalarTower P f (𝟙 S)).hom =
      Functor.whiskerLeft (coefficientChange P f) (modelScalarUnit P S).hom ≫
        (Functor.rightUnitor _).hom := by
  letI : Algebra R S := f.hom.toRingHom.toAlgebra
  apply NatTrans.ext
  funext A
  apply ObjectProperty.hom_ext
  exact structureScalarTower_rightUnit (k := R) (R := S) A.obj

/-- The coefficient pseudofunctor on all models of a fixed presentation. -/
private def modelCoefficients (P : Presentation k) :
    Pseudofunctor (LocallyDiscrete (CommAlgCat.{u} k)) Cat := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun R => Cat.of (Models P R))
    (fun f => (coefficientChange P f).toCatHom)
    (fun R => Cat.Hom.isoMk (modelScalarUnit P R))
    (fun f g => Cat.Hom.isoMk (modelScalarTower P f g).symm) ?_ ?_ ?_
  · intro R S T U f g h
    ext1
    let e₁ := modelScalarTower P (f ≫ g) h
    let e₂ := Functor.isoWhiskerRight (modelScalarTower P f g) (coefficientChange P h)
    let e₃ := Functor.isoWhiskerLeft (coefficientChange P f) (modelScalarTower P g h)
    let e₄ := modelScalarTower P f (g ≫ h)
    change e₁.inv ≫ e₂.inv ≫ (Functor.associator _ _ _).hom ≫ e₃.hom ≫ e₄.hom = _
    have coherence : e₂.hom ≫ e₁.hom = (Functor.associator _ _ _).hom ≫ e₃.hom ≫ e₄.hom :=
      modelScalar_assoc P f g h
    have rearranged : e₃.hom ≫ e₄.hom =
        (Functor.associator _ _ _).inv ≫ e₂.hom ≫ e₁.hom := by
      rw [coherence]
      simp
    simp [rearranged]
  · intro R S f
    ext1
    let e₁ := modelScalarTower P (𝟙 R) f
    let e₂ := Functor.isoWhiskerRight (modelScalarUnit P R) (coefficientChange P f)
    let e₃ := (coefficientChange P f).leftUnitor
    change e₁.inv ≫ e₂.hom ≫ e₃.hom = _
    have coherence : e₁.hom = e₂.hom ≫ e₃.hom := modelScalar_id_comp P f
    simp [← coherence]
  · intro R S f
    ext1
    let e₁ := modelScalarTower P f (𝟙 S)
    let e₂ := Functor.isoWhiskerLeft (coefficientChange P f) (modelScalarUnit P S)
    let e₃ := (coefficientChange P f).rightUnitor
    change e₁.inv ≫ e₂.hom ≫ e₃.hom = _
    have coherence : e₁.hom = e₂.hom ≫ e₃.hom := modelScalar_comp_id P f
    simp [← coherence]

/-- Descend tensor model pullback to derivable-comparison classes of interpretations.
Equality of pullback functors for equivalent representatives makes the theory action well defined. -/
private def quotientModelPullback {P Q : Presentation k} (i : P ⟶ Q) (R : CommAlgCat.{u} k) :
    Models Q R ⥤ Models P R :=
  Quotient.liftOn i (fun j => modelPullback j R) (fun x y h => modelPullback_eq x y h R)

/-- Collect tensor model pullbacks and scalar-extension pseudofunctors into rows for
Setting 7.1, using the model coefficient square to supply interchange at each theory arrow. -/
private def tensorRows (k : Type u) [CommRing k] :
    TheoryRows (CommAlgCat.{u} k) (Presentation k)ᵒᵖ where
  coeff P := modelCoefficients P.unop
  pull R {X Y} i := (quotientModelPullback i.unop R).toCatHom
  pull_id R P := Cat.ext (modelPullback_identity P.unop R)
  pull_comp R {X Y Z} f g := by
    apply Cat.ext
    exact Quotient.inductionOn₂ (motive := fun a b => quotientModelPullback (a ≫ b) R =
      quotientModelPullback b R ⋙ quotientModelPullback a R) g.unop f.unop
      (fun i j => (modelPullback_comp i j R).symm)
  square {R S} f {X Y} i := by
    apply Cat.ext
    exact Quotient.inductionOn i.unop (fun j => model_coefficient_square j f)

/-- Evaluation at a sort detects equality transport as identity whenever the
two model structures have the same underlying module at that sort. -/
private def sortEvaluation (P : Presentation k) (R : CommAlgCat.{u} k) (s : P.signature.SortType) :
    Models P R ⥤ ModuleCat.{u} R where
  obj M := M.obj.carrier s
  map h := ModuleCat.ofHom (h.hom.onSort s)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Use evaluation at all sorts as a jointly faithful family on tensor model maps.
This reduces unit and compositor modification squares to the existing linear scalar comparisons. -/
private theorem sortEvaluation_ext {P : Presentation k} {R : CommAlgCat.{u} k}
    {M N : Models P R} {a b : M ⟶ N} (h : ∀ s, (sortEvaluation P R s).map a =
      (sortEvaluation P R s).map b) : a = b := by
  apply ObjectProperty.hom_ext
  apply TensorStructure.Hom.ext
  funext s
  exact congrArg ModuleCat.Hom.hom (h s)

/-- Read a reduct's action on a model map at one source sort as the original map
at its translated sort. This identifies the two sides of the scalar coherence tests. -/
private theorem pullSortMap {P Q : Presentation k} (i : Interpretation P Q) (R : CommAlgCat.{u} k)
    {M N : Models Q R} (h : M ⟶ N) (s : P.signature.SortType) :
    (sortEvaluation P R s).map ((modelPullback i R).map h) =
      (sortEvaluation Q R (i.onSort s)).map h := rfl

/-- Read the model scalar-unit component at one sort as the original module
scalar-unit map, so theory naturality can be checked without unfolding Law witnesses. -/
private theorem unitSortMap (P : Presentation k) (R : CommAlgCat.{u} k)
    (M : Models P R) (s : P.signature.SortType) :
    (sortEvaluation P R s).map ((modelScalarUnit P R).hom.app M) =
      ModuleCat.ofHom (scalarUnit (k := R) (M := M.obj.carrier s)).toLinearMap := rfl

/-- Read the inverse model scalar-tower component at one sort as the module tower
inverse. The displayed algebra instances fix the scalar tower used in the compositor naturality test. -/
private theorem towerInvSortMap (P : Presentation k) {R S U : CommAlgCat.{u} k}
    (f : R ⟶ S) (g : S ⟶ U) (M : Models P R) (s : P.signature.SortType) :
    letI : Algebra R S := f.hom.toRingHom.toAlgebra
    letI : Algebra S U := g.hom.toRingHom.toAlgebra
    letI : Algebra R U := (f ≫ g).hom.toRingHom.toAlgebra
    letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq fun _ => rfl
    (sortEvaluation P U s).map ((modelScalarTower P f g).inv.app M) =
      ModuleCat.ofHom (scalarTower (k := R) (R := S) (S := U) (M := M.obj.carrier s)).symm.toLinearMap := rfl

/-- Check coefficient-unit naturality for a written tensor interpretation by
jointly faithful sort evaluations. Both paths become the same original module scalar-unit map. -/
private theorem tensorUnitAtRepresentative {P Q : Presentation k} (i : Interpretation P Q)
    (R : CommAlgCat.{u} k) : (tensorRows k).UnitAt R i.arrow.op := by
  refine TheoryRows.rectangle_by_tests (p := (modelPullback i R).toCatHom)
    (q := (modelPullback i R).toCatHom) (modelScalarUnit Q R).hom.toCatHom₂
    (modelScalarUnit P R).hom.toCatHom₂ ((tensorRows k).square (𝟙 R) i.arrow.op)
    (show (modelPullback i R).toCatHom ≫ 𝟙 _ = 𝟙 _ ≫ (modelPullback i R).toCatHom by simp)
    (sortEvaluation P R) (sortEvaluation_ext (P := P) (R := R)) ?_
  intro M s
  exact (heq_of_eq (unitSortMap P R ((modelPullback i R).obj M) s)).trans
    (heq_of_eq ((pullSortMap i R ((modelScalarUnit Q R).hom.app M) s).trans
      (unitSortMap Q R M (i.onSort s)))).symm

/-- Extend the representative coefficient-unit square to every quotient theory
arrow. This supplies unit naturality for assembling the tensor coefficient-theory family. -/
private theorem tensorUnitNatural (R : CommAlgCat.{u} k) : (tensorRows k).UnitNatural R := by
  intro X Y i
  exact Quotient.inductionOn (motive := fun a : Y.unop ⟶ X.unop => (tensorRows k).UnitAt R a.op)
    i.unop (fun j => tensorUnitAtRepresentative j R)

/-- Check coefficient-compositor naturality for a written interpretation by sort
evaluation. Each path is identified with the same inverse scalar-tower map on the translated carrier. -/
private theorem tensorCompAtRepresentative {P Q : Presentation k} (i : Interpretation P Q)
    {R S U : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ U) :
    (tensorRows k).CompAt f g i.arrow.op := by
  refine TheoryRows.rectangle_by_tests (p := (modelPullback i R).toCatHom)
    (q := (modelPullback i U).toCatHom) (modelScalarTower Q f g).inv.toCatHom₂
    (modelScalarTower P f g).inv.toCatHom₂ ((tensorRows k).square (f ≫ g) i.arrow.op)
    ((tensorRows k).comp_square f g i.arrow.op) (sortEvaluation P U)
    (sortEvaluation_ext (P := P) (R := U)) ?_
  intro M s
  exact (heq_of_eq (towerInvSortMap P f g ((modelPullback i R).obj M) s)).trans
    (heq_of_eq ((pullSortMap i U ((modelScalarTower Q f g).inv.app M) s).trans
      (towerInvSortMap Q f g M (i.onSort s)))).symm

/-- Descend coefficient-compositor naturality from written interpretations to all
quotient theory arrows, supplying the composition modification required by Setting 7.1. -/
private theorem tensorCompNatural {R S U : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ U) :
    (tensorRows k).CompNatural f g := by
  intro X Y i
  exact Quotient.inductionOn (motive := fun a : Y.unop ⟶ X.unop => (tensorRows k).CompAt f g a.op)
    i.unop (fun j => tensorCompAtRepresentative j f g)

/-- The common family uses the evaluated maps and the original scalar unit and tower;
its coherence includes the three-stage pure-tensor computation. -/
theorem bundled (k : Type u) [CommRing k] :
    ∃ F : CoefficientTheoryFamily (CommAlgCat.{u} k) (Presentation k),
      (∀ A P, F.fiber A P = Cat.of (Models P A)) ∧
      (∀ A {P Q} (i : Interpretation P Q), HEq (F.theoryPullback A i.arrow) (modelPullback i A)) ∧
      (∀ {A B} (f : A ⟶ B) P, HEq (F.coefficientChange f P) (coefficientChange P f)) ∧
      (∀ A P, HEq (F.theoryUnit A P) (eqToIso (modelPullback_identity P A).symm)) ∧
      (∀ A {P Q W} (i : Interpretation P Q) (j : Interpretation Q W),
        HEq (F.theoryComposition A i.arrow j.arrow) (eqToIso (modelPullback_comp i j A))) ∧
      (∀ A P, HEq (F.coefficientUnit A P) (modelScalarUnit P A)) ∧
      (∀ {A B C} (f : A ⟶ B) (g : B ⟶ C) P,
        HEq (F.coefficientComposition f g P) (modelScalarTower P f g)) ∧
      (∀ {A B} (f : A ⟶ B) {P Q} (i : Interpretation P Q),
        HEq (F.interchange f i.arrow) (eqToIso (model_coefficient_square i f))) := by
  refine ⟨(tensorRows k).assemble tensorUnitNatural tensorCompNatural, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro R T
    exact heq_of_eq ((tensorRows k).readUnit tensorUnitNatural tensorCompNatural R T)
  · intro R X Y Z i j
    exact heq_of_eq ((tensorRows k).readComp tensorUnitNatural tensorCompNatural R i.arrow j.arrow)
  · intro R P
    exact heq_of_eq ((tensorRows k).readCoeffUnit tensorUnitNatural tensorCompNatural R P)
  · intro R S U f g P
    exact heq_of_eq ((tensorRows k).readCoeffComp tensorUnitNatural tensorCompNatural f g P)
  · intro R S f X Y i
    exact heq_of_eq ((tensorRows k).readInterchange tensorUnitNatural tensorCompNatural f i.arrow)

/-- Construction 4.8 with separately specified relation and partial-domain
modules. Total operations and quantities still accept full typed programs.
The specified domain inclusions and value maps are transported along their typed slots. -/
structure SpecifiedDomainSubstitution (k : Type u) (S T : Signature.{u}) extends Substitution k S T where
  relation : S.Rel → T.Rel
  partialOp : S.Partial → T.Partial
  relationInputs : ∀ r, (S.relInputs r).map onSort = T.relInputs (relation r)
  partialInputs : ∀ p, (S.partialArity p).inputs.map onSort = (T.partialArity (partialOp p)).inputs
  partialOutput : ∀ p, onSort (S.partialArity p).output = (T.partialArity (partialOp p)).output

/-- The actual linear isomorphism of the renamed input tensor with the specified input module. -/
def domainInputs (A : TensorStructure R T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (Δ : List T.SortType) (h : Γ.map f = Δ) :
    InputTensor R (A.carrier ∘ f) Γ ≃ₗ[R] InputTensor R A.carrier Δ := by
  subst Δ
  exact renamedArgumentsEquiv (S := S) A f Γ

/-- Pullback of an actual model with specified submodules, including the whole partial value map. -/
def domainStructure (i : SpecifiedDomainSubstitution R S T) (A : TensorDomainStructure R T) :
    TensorDomainStructure R S where
  toTensorStructure := structurePullback i.toSubstitution A.toTensorStructure
  rel r := (A.rel (i.relation r)).comap
    (domainInputs A.toTensorStructure i.onSort _ _ (i.relationInputs r)).toLinearMap
  dom p := (A.dom (i.partialOp p)).comap
    (domainInputs A.toTensorStructure i.onSort _ _ (i.partialInputs p)).toLinearMap
  partialValue p :=
    let d := (domainInputs A.toTensorStructure i.onSort _ _ (i.partialInputs p)).toLinearMap
    let D := A.dom (i.partialOp p)
    let factor := (d.comp (D.comap d).subtype).codRestrict D (fun x => x.property)
    ((eqToIso (congrArg A.carrier (i.partialOutput p).symm)).hom.hom).comp
      ((A.partialValue (i.partialOp p)).comp factor)

/-- Commute a structure morphism with transport between equal sort indices.
This aligns output casts when restricting specified partial values and their preserving morphisms. -/
private theorem domainCarrier_naturality {A B : TensorStructure R T}
    (g : A ⟶ B) {s t : T.SortType} (e : s = t) (x : A.carrier s) :
    (eqToIso (congrArg B.carrier e)).hom (g.onSort s x) =
      g.onSort t ((eqToIso (congrArg A.carrier e)).hom x) := by
  cases e
  rfl

/-- Commute ordered-input reindexing with the tensor map induced by a structure
morphism. This transfers preservation of relation and partial-domain membership to a specified-domain reduct. -/
private theorem domainInputs_map {A B : TensorStructure R T} (i : Substitution R S T)
    (g : A ⟶ B) (Γ : List S.SortType) (Δ : List T.SortType) (e : Γ.map i.onSort = Δ)
    (z : InputTensor R (A.carrier ∘ i.onSort) Γ) :
    domainInputs B i.onSort Γ Δ e (TensorDomainStructure.inputMap ((pullback i).map g) Γ z) =
      TensorDomainStructure.inputMap g Δ (domainInputs A i.onSort Γ Δ e z) := by
  subst Δ
  have maps : (renamedArgumentsEquiv (S := S) B i.onSort Γ).toLinearMap.comp
      (TensorDomainStructure.inputMap ((pullback i).map g) Γ) =
      (TensorDomainStructure.inputMap g (Γ.map i.onSort)).comp
        (renamedArgumentsEquiv (S := S) A i.onSort Γ).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change renamedArgumentsEquiv B i.onSort Γ
        (PiTensorProduct.map (fun j : TensorPosition Γ => g.onSort (i.onSort j.1))
          (PiTensorProduct.tprod R x)) =
      PiTensorProduct.map (fun j : TensorPosition (Γ.map i.onSort) => g.onSort j.1)
        (renamedArgumentsEquiv A i.onSort Γ (PiTensorProduct.tprod R x))
    simp only [PiTensorProduct.map_tprod, renamedArgumentsEquiv_tprod]
    apply congrArg (PiTensorProduct.tprod R)
    funext j
    obtain ⟨l, rfl⟩ := (TensorPosition.mapEquiv i.onSort Γ).surjective j
    rw [renameArguments_apply_mapEquiv, renameArguments_apply_mapEquiv]
    exact domainCarrier_naturality g (congrArg Sigma.fst (TensorPosition.mapEquiv_apply i.onSort Γ l)).symm (x l)
  exact DFunLike.congr_fun maps z

/-- Restrict a specified-domain diagram morphism along its typed substitution.
Input naturality transfers membership preservation, and output transport preserves the entire partial value map. -/
private def domainMap (i : SpecifiedDomainSubstitution R S T) {A B : TensorDomainStructure.Diagrams R T}
    (h : A ⟶ B) : (show TensorDomainStructure.Diagrams R S from domainStructure i A) ⟶
      (show TensorDomainStructure.Diagrams R S from domainStructure i B) := by
  let g := TensorDomainStructure.forgetHom h
  let gi := (pullback i.toSubstitution).map g
  let a := TensorDomainStructure.readLinearArrow h
  have rel r (x : (domainStructure i A).rel r) :
      TensorDomainStructure.inputMap gi (S.relInputs r) x.val ∈ (domainStructure i B).rel r := by
    change domainInputs B.toTensorStructure i.onSort _ _ (i.relationInputs r)
      (TensorDomainStructure.inputMap gi _ x.val) ∈ B.rel (i.relation r)
    rw [domainInputs_map i.toSubstitution g]
    exact a.relation (i.relation r) ⟨_, x.property⟩
  have dom p (x : (domainStructure i A).dom p) :
      TensorDomainStructure.inputMap gi (S.partialArity p).inputs x.val ∈ (domainStructure i B).dom p := by
    change domainInputs B.toTensorStructure i.onSort _ _ (i.partialInputs p)
      (TensorDomainStructure.inputMap gi _ x.val) ∈ B.dom (i.partialOp p)
    rw [domainInputs_map i.toSubstitution g]
    exact a.domain (i.partialOp p) ⟨_, x.property⟩
  refine TensorDomainStructure.homOfLinearMaps gi rel dom ?_
  intro p x
  let x' : A.dom (i.partialOp p) := ⟨domainInputs A.toTensorStructure i.onSort _ _ (i.partialInputs p) x.val, x.property⟩
  let y' : B.dom (i.partialOp p) := ⟨domainInputs B.toTensorStructure i.onSort _ _ (i.partialInputs p)
    (TensorDomainStructure.inputMap gi _ x.val), dom p x⟩
  change g.onSort _ ((eqToIso (congrArg A.carrier (i.partialOutput p).symm)).hom (A.partialValue _ x')) =
    (eqToIso (congrArg B.carrier (i.partialOutput p).symm)).hom (B.partialValue _ y')
  refine (domainCarrier_naturality g (i.partialOutput p).symm (A.partialValue _ x')).symm.trans ?_
  apply congrArg (fun v => (eqToIso (congrArg B.carrier (i.partialOutput p).symm)).hom v)
  refine (a.value (i.partialOp p) x').trans (congrArg (B.partialValue _) (Subtype.ext ?_))
  exact (domainInputs_map i.toSubstitution g _ _ (i.partialInputs p) x.val).symm

/-- Every domain-preserving linear family restricts; no reflection of membership is assumed. -/
def domainPullback (i : SpecifiedDomainSubstitution R S T) :
    TensorDomainStructure.Diagrams R T ⥤ TensorDomainStructure.Diagrams R S where
  obj := domainStructure i
  map h := domainMap i h
  map_id _ := TensorDomainStructure.hom_ext fun _ => rfl
  map_comp _ _ := TensorDomainStructure.hom_ext fun _ => rfl

/-- Relate a submodule inclusion to the inclusion of its inverse image under a
linear equivalence. This square is the source of the scalar-extension comparison for renamed domains. -/
private theorem domainSubtype_square {X Y : Type u} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (e : X ≃ₗ[k] Y) (D : Submodule k Y) :
    D.subtype.comp (e.ofSubmodule' D).toLinearMap =
      e.toLinearMap.comp (D.comap e.toLinearMap).subtype := by
  exact LinearMap.ext fun _ => rfl

/-- Extend the inverse-image inclusion square to coefficients and evaluate it on
a domain tensor. This compares the two domain presentations before proving equality of their images. -/
private theorem domainSubtype_change [Algebra k R] {X Y : Type u} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (e : X ≃ₗ[k] Y) (D : Submodule k Y)
    (z : R ⊗[k] (D.comap e.toLinearMap)) :
    D.subtype.baseChange R ((e.ofSubmodule' D).baseChange k R _ _ z) =
      e.toLinearMap.baseChange R ((D.comap e.toLinearMap).subtype.baseChange R z) := by
  have b := congrArg (fun m : D.comap e.toLinearMap →ₗ[k] Y => m.baseChange R) (domainSubtype_square e D)
  simp only [LinearMap.baseChange_comp] at b
  exact DFunLike.congr_fun b z

/-- Transfer universal injectivity of a domain inclusion along a linear equivalence.
This is the admissibility step that permits scalar extension after specified-domain restriction. -/
private theorem domainComap_admits {X Y : Type u} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (e : X ≃ₗ[k] Y) (D : Submodule k Y)
    (h : UniversallyInjective D.subtype) : UniversallyInjective (D.comap e.toLinearMap).subtype := by
  intro R _ _ x y hxy
  apply ((e.ofSubmodule' D).baseChange k R _ _).injective
  apply h R
  rw [domainSubtype_change, domainSubtype_change, hxy]

/-- Pullback of a specified-domain structure preserves admissibility for scalar extension. -/
theorem domain_admits_baseChange (i : SpecifiedDomainSubstitution k S T) (A : TensorDomainStructure k T)
    (hA : A.AdmitsBaseChange) : (domainStructure i A).AdmitsBaseChange := by
  intro p
  exact domainComap_admits (domainInputs A.toTensorStructure i.onSort _ _ (i.partialInputs p))
    (A.dom (i.partialOp p)) (hA (i.partialOp p))

/-- Apply a coefficient map to the replacement programs while retaining the
relation and partial-operation names and their typing equalities. This syntactic
construction does not require an admissibility hypothesis on a model. -/
def SpecifiedDomainSubstitution.mapScalars (i : SpecifiedDomainSubstitution k S T) (b : k →+* R) :
    SpecifiedDomainSubstitution R S T where
  toSubstitution := i.toSubstitution.mapScalars b
  relation := i.relation
  partialOp := i.partialOp
  relationInputs := i.relationInputs
  partialInputs := i.partialInputs
  partialOutput := i.partialOutput

/-- Commute sort-equality transport with a unit pure tensor in scalar extension.
This is the carrier calculation used to match renamed input positions after base change. -/
private theorem domainCarrier_unit [Algebra k R] (A : TensorStructure k T)
    {s t : T.SortType} (e : s = t) (x : A.carrier s) :
    (eqToIso (congrArg (extendStructure k R A).carrier e)).hom
        ((1 : R) ⊗ₜ[k] x) = (1 : R) ⊗ₜ[k] (eqToIso (congrArg A.carrier e)).hom x := by
  cases e
  rfl

/-- Scalar-extended maps out of an input tensor agree if they agree on all pure input tuples. -/
theorem domainChangedInput_ext [Algebra k R] {K : Type u} (M : K → ModuleCat.{u} k)
    (Γ : List K) {Y : Type u} [AddCommGroup Y] [Module R Y]
    {a b : R ⊗[k] InputTensor k M Γ →ₗ[R] Y}
    (h : ∀ x : (j : TensorPosition Γ) → M j.1,
      a ((1 : R) ⊗ₜ[k] PiTensorProduct.tprod k x) = b ((1 : R) ⊗ₜ[k] PiTensorProduct.tprod k x)) :
    a = b := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul r y =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      rw [← TensorProduct.smul_tmul (R := k) (R' := k) c r (PiTensorProduct.tprod k x)]
      have hr : (c • r) ⊗ₜ[k] PiTensorProduct.tprod k x =
          (c • r) • ((1 : R) ⊗ₜ[k] PiTensorProduct.tprod k x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hr, map_smul, map_smul, h x]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

/-- Commute the ordered-input reindexing equivalence with input-tensor base change.
The pure-tuple calculation retains every argument occurrence even when the sort map merges sorts. -/
private theorem domainInputs_baseChange [Algebra k R] (A : TensorStructure k T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (Δ : List T.SortType) (e : Γ.map f = Δ) :
    (domainInputs (extendStructure k R A) f Γ Δ e).toLinearMap.comp
      (inputTensorBaseChange k (A.carrier ∘ f) R Γ).toLinearMap =
    (inputTensorBaseChange k A.carrier R Δ).toLinearMap.comp
      ((domainInputs A f Γ Δ e).toLinearMap.baseChange R) := by
  subst Δ
  apply domainChangedInput_ext (A.carrier ∘ f) Γ
  intro x
  change renamedArgumentsEquiv (extendStructure k R A) f Γ
      (inputTensorBaseChange k (A.carrier ∘ f) R Γ ((1 : R) ⊗ₜ[k] PiTensorProduct.tprod k x)) =
    inputTensorBaseChange k A.carrier R (Γ.map f)
      ((renamedArgumentsEquiv A f Γ).toLinearMap.baseChange R ((1 : R) ⊗ₜ[k] PiTensorProduct.tprod k x))
  simp only [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, inputTensorBaseChange_unit_tprod,
    renamedArgumentsEquiv_tprod]
  let u (j : TensorPosition Γ) : (extendStructure k R A).carrier (f j.1) := (1 : R) ⊗ₜ[k] x j
  change renamedArgumentsEquiv (extendStructure k R A) f Γ (PiTensorProduct.tprod R u) = _
  rw [renamedArgumentsEquiv_tprod (S := S) (extendStructure k R A) f Γ u]
  apply congrArg (PiTensorProduct.tprod R)
  funext j
  obtain ⟨l, rfl⟩ := (TensorPosition.mapEquiv f Γ).surjective j
  rw [renameArguments_apply_mapEquiv, renameArguments_apply_mapEquiv]
  exact domainCarrier_unit (R := R) A (congrArg Sigma.fst (TensorPosition.mapEquiv_apply f Γ l)).symm (x l)

/-- Match scalar-extended points of a pulled-back domain with points of the
original extended domain under input reindexing. This supplies the witnesses for comparing their image submodules. -/
private theorem domainChangedPoint [Algebra k R] (A : TensorStructure k T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (Δ : List T.SortType) (e : Γ.map f = Δ)
    (D : Submodule k (InputTensor k A.carrier Δ)) (z : R ⊗[k] D.comap (domainInputs A f Γ Δ e).toLinearMap) :
    domainInputs (extendStructure k R A) f Γ Δ e
        (extendDomainMap (M := A.carrier ∘ f) R (D.comap (domainInputs A f Γ Δ e).toLinearMap).subtype z) =
      extendDomainMap R D.subtype (((domainInputs A f Γ Δ e).ofSubmodule' D).baseChange k R _ _ z) := by
  let d := domainInputs A f Γ Δ e
  have h := DFunLike.congr_fun (domainInputs_baseChange (R := R) A f Γ Δ e)
    ((D.comap d.toLinearMap).subtype.baseChange R z)
  exact h.trans (congrArg (inputTensorBaseChange k A.carrier R Δ) (domainSubtype_change d D z).symm)

/-- Identify scalar extension of a pulled-back domain with the inverse image of
the original extended domain. The base-changed submodule equivalence compares both image-membership directions. -/
private theorem domainChangedRange [Algebra k R] (A : TensorStructure k T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (Δ : List T.SortType) (e : Γ.map f = Δ) (D : Submodule k (InputTensor k A.carrier Δ)) :
    extendedDomain (M := A.carrier ∘ f) R (D.comap (domainInputs A f Γ Δ e).toLinearMap).subtype =
      (extendedDomain R D.subtype).comap (domainInputs (extendStructure k R A) f Γ Δ e).toLinearMap := by
  let d := domainInputs A f Γ Δ e
  let dR := domainInputs (extendStructure k R A) f Γ Δ e
  let q := (d.ofSubmodule' D).baseChange k R _ _
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨q z, (domainChangedPoint A f Γ Δ e D z).symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := q.surjective w
    exact ⟨z, dR.injective ((domainChangedPoint A f Γ Δ e D z).trans hw)⟩

/-- Compute an extended partial value using a chosen tensor representative of its
domain point. Universal injectivity of the domain inclusion ensures that the extended value is well defined. -/
private theorem domainPartial_at [Algebra k R] {K : Type u} {M : K → ModuleCat.{u} k}
    {Γ : List K} {V : Type u} [AddCommGroup V] [Module k V]
    (D : Submodule k (InputTensor k M Γ)) (v : D →ₗ[k] V) (h : UniversallyInjective D.subtype)
    (x : extendedDomain R D.subtype) (z : R ⊗[k] D) (hz : extendDomainMap R D.subtype z = x.val) :
    extendTypedPartial R D.subtype v h x = v.baseChange R z :=
  (congrArg (extendTypedPartial R D.subtype v h) (Subtype.ext hz.symm)).trans
    (extendTypedPartial_apply _ _ _ z)

/-- Commute scalar extension of an entire partial value map with input and output
reindexing. Universal injectivity supplies well-defined extension, while equal underlying points align the domains. -/
private theorem domainPartial_change [Algebra k R] (A : TensorStructure k T) (f : S.SortType → T.SortType)
    (Γ : List S.SortType) (Δ : List T.SortType) (e : Γ.map f = Δ)
    (D : Submodule k (InputTensor k A.carrier Δ)) (hD : UniversallyInjective D.subtype)
    {s t : T.SortType} (out : s = t) (v : D →ₗ[k] A.carrier t)
    (x : extendedDomain (M := A.carrier ∘ f) R (D.comap (domainInputs A f Γ Δ e).toLinearMap).subtype)
    (y : (extendedDomain R D.subtype).comap (domainInputs (extendStructure k R A) f Γ Δ e).toLinearMap)
    (hxy : x.val = y.val) :
    extendTypedPartial R (D.comap (domainInputs A f Γ Δ e).toLinearMap).subtype
        (((eqToIso (congrArg A.carrier out.symm)).hom.hom).comp
          (v.comp ((domainInputs A f Γ Δ e).ofSubmodule' D).toLinearMap))
        (domainComap_admits _ D hD) x =
      (eqToIso (congrArg (extendStructure k R A).carrier out.symm)).hom
        (extendTypedPartial R D.subtype v hD
          ((domainInputs (extendStructure k R A) f Γ Δ e).ofSubmodule' _ y)) := by
  subst t
  let d := domainInputs A f Γ Δ e
  let dR := domainInputs (extendStructure k R A) f Γ Δ e
  let q := d.ofSubmodule' D
  let P := D.comap d.toLinearMap
  obtain ⟨z, hz⟩ := x.property
  let w := q.baseChange k R _ _ z
  have hy : extendDomainMap R D.subtype w = (dR.ofSubmodule' _ y).val :=
    (domainChangedPoint A f Γ Δ e D z).symm.trans (congrArg dR (hz.trans hxy))
  change extendTypedPartial R P.subtype (v.comp q.toLinearMap) _ x =
    extendTypedPartial R D.subtype v hD (dR.ofSubmodule' _ y)
  rw [domainPartial_at P _ _ x z hz, domainPartial_at D v hD _ w hy]
  exact DFunLike.congr_fun (LinearMap.baseChange_comp (A := R) q.toLinearMap v) z

/-- A tensor domain structure is determined by its tensor structure, relations, domains, and partial values. -/
theorem domainData_ext {A B : TensorDomainStructure R S} (h : A.toTensorStructure = B.toTensorStructure)
    (hr : HEq A.rel B.rel) (hd : HEq A.dom B.dom) (hv : HEq A.partialValue B.partialValue) : A = B := by
  rcases A with ⟨A, ar, ad, av⟩
  rcases B with ⟨B, br, bd, bv⟩
  change A = B at h
  subst B
  have hr' : ar = br := eq_of_heq hr
  subst br
  have hd' : ad = bd := eq_of_heq hd
  subst bd
  have hv' : av = bv := eq_of_heq hv
  subst bv
  rfl

/-- Partial linear maps on equal domains agree if their values agree on equal underlying inputs. -/
theorem domainValues_heq {J : Type u} {X Y : J → Type u}
    [∀ j, AddCommGroup (X j)] [∀ j, Module R (X j)] [∀ j, AddCommGroup (Y j)] [∀ j, Module R (Y j)]
    {D E : (j : J) → Submodule R (X j)} {v : (j : J) → D j →ₗ[R] Y j}
    {w : (j : J) → E j →ₗ[R] Y j} (hD : D = E)
    (h : ∀ j (x : D j) (y : E j), x.val = y.val → v j x = w j y) : HEq v w := by
  subst E
  exact heq_of_eq (funext fun j => LinearMap.ext fun x => h j x x rfl)

/-- Extending scalars commutes with pullback of relations, specified domains, and partial values. -/
theorem domain_coefficient_square [Algebra k R] (i : SpecifiedDomainSubstitution k S T)
    (A : TensorDomainStructure k T) (hA : A.AdmitsBaseChange) :
    TensorDomainStructure.extend R (domainStructure i A) (domain_admits_baseChange i A hA) =
      domainStructure (i.mapScalars (algebraMap k R)) (TensorDomainStructure.extend R A hA) := by
  let L := TensorDomainStructure.extend R (domainStructure i A) (domain_admits_baseChange i A hA)
  let N := domainStructure (i.mapScalars (algebraMap k R)) (TensorDomainStructure.extend R A hA)
  have hr : L.rel = N.rel := funext fun r =>
    domainChangedRange (R := R) A.toTensorStructure i.onSort _ _ (i.relationInputs r) (A.rel _)
  have hd : L.dom = N.dom := funext fun p =>
    domainChangedRange (R := R) A.toTensorStructure i.onSort _ _ (i.partialInputs p) (A.dom _)
  refine domainData_ext (A := L) (B := N) (Functor.congr_obj (coefficient_square (R := R) i.toSubstitution) A.toTensorStructure)
    (heq_of_eq hr) (heq_of_eq hd) ?_
  apply domainValues_heq (X := fun p : S.Partial => InputTensor R L.carrier (S.partialArity p).inputs)
    (Y := fun p : S.Partial => (L.carrier (S.partialArity p).output : Type u)) (v := L.partialValue)
    (w := N.partialValue) hd
  intro p x y hxy
  exact domainPartial_change A.toTensorStructure i.onSort _ _ (i.partialInputs p) (A.dom (i.partialOp p))
    (hA _) (i.partialOutput p) (A.partialValue _) x y hxy

end TensorTheory
end SHIGURE.SemanticChanges
