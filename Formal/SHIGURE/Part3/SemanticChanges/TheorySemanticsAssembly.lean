import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily

/-! # Assembling coefficient and theory rows

## Implementation notes

Actual coefficient pseudofunctors and theory-pullback functors determine the
nested family. Unit and composition transport lemmas prove the required
modifications; no scheme or tensor implementation is imported into this core.
-/

open CategoryTheory Opposite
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
theorem unitOfTransport (R : B)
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
theorem compOfTransport {R S U : B} (f : R ⟶ S) (g : S ⟶ U)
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
theorem natIso_transport {C E : Cat.{cv,cu}} {F G : C ⟶ E} (p : F = G) :
    Cat.Hom.toNatIso (eqToIso p) = eqToIso (congrArg Cat.Hom.toFunctor p) := by
  cases p
  rfl

/-- Compare the inverse of a transported `Cat` isomorphism with ordinary inverse
transport, as required when reading the assembled theory unit and composition comparisons. -/
theorem natIso_transport_symm {C E : Cat.{cv,cu}} {F G : C ⟶ E} (p : F = G) :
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

end SHIGURE.SemanticChanges
