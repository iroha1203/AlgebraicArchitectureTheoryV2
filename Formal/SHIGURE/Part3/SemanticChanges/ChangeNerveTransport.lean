import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveSimplicial
import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily
import Formal.SHIGURE.Part1.ContextModels

/-! # Transport of the complete change nerve

Theorem 7.7: actual semantic functors act on every finite chain and every
invertible comparison, and natural isomorphisms act at every vertex. All
simplex operations commute with this action. A semantic pseudofunctor induces
one on every level, with coherence derived from its original coherence.

## Implementation notes

Postcomposition in mathlib's functor categories is used before taking cores.
Consequently no equivalence or naturality certificate is supplied as input.
The coefficient and theory restriction specializations use the original
`CoefficientTheoryFamily` functors and its actual interchange isomorphism.
-/

universe u v w z t h b bh j jh

namespace SHIGURE.SemanticChanges

open CategoryTheory CategoryTheory.Functor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]

/-- API for the transport of Theorem 7.7: every comparison component is mapped
by the original semantic functor. The simp direction exposes that component. -/
@[simp] theorem changeNerveMap_map_component (F : C ⥤ D) (n : ℕ)
    {X Y : ChangeNerveGroupoid C n} (f : X ⟶ Y) (i : Fin (n + 1)) :
    (((changeNerveMap F n).map f).iso.app i).hom =
      F.map ((f.iso.app i).hom) := rfl

/-- Vertex evaluation commutes with actual semantic transport. -/
theorem changeNerveMap_vertex (F : C ⥤ D) (n : ℕ) (i : Fin (n + 1)) :
    changeNerveMap F n ⋙ changeNerveVertex D n i =
      changeNerveVertex C n i ⋙ F.core := rfl

/-- Theorem 7.7: a natural isomorphism of transports compares all chains,
with the original isomorphism at every vertex. -/
def changeNerveMapIso {F G : C ⥤ D} (e : F ≅ G) (n : ℕ) :
    changeNerveMap F n ≅ changeNerveMap G n :=
  ((whiskeringRight (Fin (n + 1)) C D).mapIso e).core

/-- Readout for the natural isomorphism API; simp exposes its original component. -/
@[simp] theorem changeNerveMapIso_component {F G : C ⥤ D} (e : F ≅ G) (n : ℕ)
    (X : ChangeNerveGroupoid C n) (i : Fin (n + 1)) :
    (((changeNerveMapIso e n).hom.app X).iso.app i).hom =
      e.hom.app (X.of.obj i) := rfl

/-- The transported comparison commutes with every long edge. -/
theorem changeNerveMapIso_edge {F G : C ⥤ D} (e : F ≅ G) {n : ℕ}
    (X : ChangeNerveGroupoid C n) (i j : Fin (n + 1)) (hij : i ≤ j) :
    F.map (changeNerveEdge X i j hij) ≫ e.hom.app (X.of.obj j) =
      e.hom.app (X.of.obj i) ≫ G.map (changeNerveEdge X i j hij) :=
  e.hom.naturality _

/-- Identity semantic transport fixes each complete chain groupoid. -/
def changeNerveMapId (C : Type u) [Category.{v} C] (n : ℕ) :
    changeNerveMap (𝟭 C) n ≅ 𝟭 (ChangeNerveGroupoid C n) := Iso.refl _

/-- Successive transports agree with transport by their original composite. -/
def changeNerveMapComp {E : Type t} [Category.{h} E]
    (F : C ⥤ D) (G : D ⥤ E) (n : ℕ) :
    changeNerveMap (F ⋙ G) n ≅ changeNerveMap F n ⋙ changeNerveMap G n := Iso.refl _

/-- Theorem 7.7: all monotone reindexings, hence every face and degeneracy,
commute with the complete transport functor. -/
theorem changeNerveMap_simplex (F : C ⥤ D) {m n : SimplexCategory} (θ : m ⟶ n) :
    changeNerveMap F n.len ⋙ changeNerveSimplexMap D θ =
      changeNerveSimplexMap C θ ⋙ changeNerveMap F m.len := rfl

/-- Naturality for every simplex action also retains the full transport comparison. -/
theorem changeNerveMapIso_simplex {F G : C ⥤ D} (e : F ≅ G)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    isoWhiskerRight (changeNerveMapIso e n.len) (changeNerveSimplexMap D θ) =
      isoWhiskerLeft (changeNerveSimplexMap C θ) (changeNerveMapIso e m.len) := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  rfl

/-- Explicit face naturality, including the two endpoint forgetful faces. -/
theorem changeNerveMap_face (F : C ⥤ D) {n : ℕ} (i : Fin (n + 2)) :
    changeNerveMap F (n + 1) ⋙ changeNerveFace D i =
      changeNerveFace C i ⋙ changeNerveMap F n := rfl

/-- Explicit degeneracy naturality for each inserted identity. -/
theorem changeNerveMap_degeneracy (F : C ⥤ D) {n : ℕ} (i : Fin (n + 1)) :
    changeNerveMap F n ⋙ changeNerveDegeneracy D i =
      changeNerveDegeneracy C i ⋙ changeNerveMap F (n + 1) := rfl

/-- Equality transport on the core retains its actual underlying natural transformation. -/
@[simp] private theorem core_eqToHom_iso_hom {A B : Core C} (e : A = B) :
    (eqToHom e).iso.hom = eqToHom (congrArg Core.of e) := by
  subst e
  rfl

/-- Theorem 7.7: a weak semantic family induces a weak family on every nerve
level. Its associativity and both units follow from the original family at
every vertex, without input coherence certificates for the nerve. -/
def changeNerveFamily {B : Type t} [Category.{h} B]
    (F : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}) (n : ℕ) :
    Pseudofunctor (LocallyDiscrete B) Cat.{v,max u v} := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun b => Cat.of (ChangeNerveGroupoid (F.obj (.mk b)) n))
    (fun f => (changeNerveMap (F.map f.toLoc).toFunctor n).toCatHom)
    (fun b => Cat.Hom.isoMk
      (changeNerveMapIso (Cat.Hom.toNatIso (F.mapId (.mk b))) n ≪≫
        changeNerveMapId _ n))
    (fun f g => Cat.Hom.isoMk
      (changeNerveMapIso (Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)) n ≪≫
        changeNerveMapComp _ _ n)) ?_ ?_ ?_
  · intro b₀ b₁ b₂ b₃ f g k
    have hc := F.map₂_associator f.toLoc g.toLoc k.toLoc
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    simpa [changeNerveMapIso, changeNerveMapComp, changeNerveMap,
      Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom] using
      congrArg (fun η => η.toNatTrans.app (X.of.obj i)) hc.symm
  · intro b₀ b₁ f
    have hc := F.map₂_left_unitor f.toLoc
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    simpa [changeNerveMapIso, changeNerveMapId, changeNerveMapComp, changeNerveMap,
      Bicategory.Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom] using
      congrArg (fun η => η.toNatTrans.app (X.of.obj i)) hc.symm
  · intro b₀ b₁ f
    have hc := F.map₂_right_unitor f.toLoc
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    simpa [changeNerveMapIso, changeNerveMapId, changeNerveMapComp, changeNerveMap,
      Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom] using
      congrArg (fun η => η.toNatTrans.app (X.of.obj i)) hc.symm

namespace CoefficientTheoryFamily

variable {B : Type b} {J : Type j} [Category.{bh} B] [Category.{jh} J]
variable (F : CoefficientTheoryFamily.{b,j,bh,jh,v,u} B J)

/-- Existing coefficient change acts on every vertex, long edge and comparison
of the full nerve of its actual semantic category. -/
def nerveCoefficientChange {R S : B} (b : R ⟶ S) (T : J) (n : ℕ) :
    ChangeNerveGroupoid (F.fiber R T) n ⥤ ChangeNerveGroupoid (F.fiber S T) n :=
  changeNerveMap (F.coefficientChange b T) n

/-- Existing contravariant theory/context interpretation acts on all chains. -/
def nerveTheoryPullback (R : B) {T T' : J} (f : T ⟶ T') (n : ℕ) :
    ChangeNerveGroupoid (F.fiber R T') n ⥤ ChangeNerveGroupoid (F.fiber R T) n :=
  changeNerveMap (F.theoryPullback R f) n

/-- The original theory pseudofunctor, including its triple coherence, induces
the nerve family at fixed coefficient. -/
def nerveTheoryFamily (R : B) (n : ℕ) :
    Pseudofunctor (LocallyDiscrete Jᵒᵖ) Cat.{v,max u v} :=
  changeNerveFamily (F.obj (.mk R)) n

/-- The original coefficient unit induces the unit on full chains. -/
def nerveCoefficientUnit (R : B) (T : J) (n : ℕ) :
    F.nerveCoefficientChange (𝟙 R) T n ≅ 𝟭 (ChangeNerveGroupoid (F.fiber R T) n) :=
  changeNerveMapIso (F.coefficientUnit R T) n ≪≫ changeNerveMapId _ n

/-- The original coefficient composition induces composition on full chains. -/
def nerveCoefficientComposition {R S E : B} (b : R ⟶ S) (c : S ⟶ E)
    (T : J) (n : ℕ) :
    F.nerveCoefficientChange b T n ⋙ F.nerveCoefficientChange c T n ≅
      F.nerveCoefficientChange (b ≫ c) T n :=
  (changeNerveMapComp _ _ n).symm ≪≫
    changeNerveMapIso (F.coefficientComposition b c T) n

/-- The actual interchange `χ` induces an interchange of full chains; the
comparison is evaluated at every vertex rather than postulated. -/
def nerveInterchange {R S : B} (b : R ⟶ S) {T T' : J} (f : T ⟶ T') (n : ℕ) :
    F.nerveTheoryPullback R f n ⋙ F.nerveCoefficientChange b T n ≅
      F.nerveCoefficientChange b T' n ⋙ F.nerveTheoryPullback S f n :=
  (changeNerveMapComp _ _ n).symm ≪≫
    changeNerveMapIso (F.interchange b f) n ≪≫ changeNerveMapComp _ _ n

/-- Coefficient transport commutes with every simplex operation, on all comparisons. -/
theorem nerveCoefficientChange_simplex {R S : B} (b : R ⟶ S) (T : J)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    F.nerveCoefficientChange b T n.len ⋙ changeNerveSimplexMap (F.fiber S T) θ =
      changeNerveSimplexMap (F.fiber R T) θ ⋙ F.nerveCoefficientChange b T m.len := rfl

/-- Theory/context pullback commutes with every simplex operation on all comparisons. -/
theorem nerveTheoryPullback_simplex (R : B) {T T' : J} (f : T ⟶ T')
    {m n : SimplexCategory} (θ : m ⟶ n) :
    F.nerveTheoryPullback R f n.len ⋙ changeNerveSimplexMap (F.fiber R T) θ =
      changeNerveSimplexMap (F.fiber R T') θ ⋙ F.nerveTheoryPullback R f m.len := rfl

end CoefficientTheoryFamily

/-- Theorem 7.7 for the existing declaration AST: actual model reducts act
on every finite chain and comparison. -/
noncomputable def changeNerveContextRestriction {P : PrimitivePresentation.{u}}
    {U V : DeclarationContext P} (inside : V ≤ U) (n : ℕ) :
    ChangeNerveGroupoid (DeclarationContext.Models U) n ⥤
      ChangeNerveGroupoid (DeclarationContext.Models V) n :=
  changeNerveMap (DeclarationContext.res inside) n

/-- The actual Part I model presheaf supplies the unit, composition and triple
coherence of context restriction on every nerve level. -/
noncomputable def changeNerveContextFamily (P : PrimitivePresentation.{u}) (n : ℕ) :
    Pseudofunctor (LocallyDiscrete (DeclarationContext P)ᵒᵖ) Cat.{u,u + 1} :=
  changeNerveFamily (DeclarationContext.modelPresheaf P).toPseudoFunctor' n

/-- Context restriction commutes with all simplex operations, including every
long edge composite and every comparison component. -/
theorem changeNerveContextRestriction_simplex {P : PrimitivePresentation.{u}}
    {U V : DeclarationContext P} (inside : V ≤ U)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    changeNerveContextRestriction inside n.len ⋙
        changeNerveSimplexMap (DeclarationContext.Models V) θ =
      changeNerveSimplexMap (DeclarationContext.Models U) θ ⋙
        changeNerveContextRestriction inside m.len := rfl

end SHIGURE.SemanticChanges
