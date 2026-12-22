import Formal.SHIGURE.Part7.LocalReconstruction.RepairTransport
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeReconstruction
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFibers

/-! # Fibers, isomorphism classes and sections for every relative input (Theorem 22.5)

## Implementation notes

Use the identified sections of Chapter 20 directly on the two total categories
of Equation (22.4). The two bases need not be identical. Their comparison acts
on the input identification, including on the arrows of a diagram. The same
pullback argument applies to an individual marked fiber and to an arbitrary
diagram of inputs. This also covers noninvertible restriction maps.
-/

noncomputable section

universe b h v u w m k i j l n d e t z

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily

namespace Presentation

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R)
  (A : Evaluation.{b,h,v,u,w,m,k} R)
  {I : Type d} [Category.{e} I] (N : U ≌ I)

/-- Compare the actual marked fibers of the total categories, with any chosen
identification from the read input to its local name. -/
def markedEquivalence (a : U) (c : I) (δ : N.functor.obj a ≅ c) :
    EndpointFiber A.projection a ≌ EndpointFiber (Grothendieck.forget (P.family A N)) c :=
  let F := pullbackMap (P.equivalence A N).functor N.functor (𝟭 (Discrete PUnit.{1}))
    (eqToIso (P.projection A N)) (Endpoint.constant N.functor a c δ)
  letI : F.IsEquivalence := Pullback.isEquivalence (P.equivalence A N).functor N.functor
    (𝟭 (Discrete PUnit.{1})) (eqToIso (P.projection A N)) (Endpoint.constant N.functor a c δ)
  F.asEquivalence

/-- Reading marked fibers preserves and reflects existence, with no chosen solution. -/
theorem marked_nonempty_iff (a : U) (c : I) (δ : N.functor.obj a ≅ c) :
    Nonempty (EndpointFiber A.projection a) ↔
      Nonempty (EndpointFiber (Grothendieck.forget (P.family A N)) c) :=
  ⟨Nonempty.map (P.markedEquivalence A N a c δ).functor.obj,
    Nonempty.map (P.markedEquivalence A N a c δ).inverse.obj⟩

/-- The Chapter 20 classes use all arrows respecting the input mark. -/
def markedClasses (a : U) (c : I) (δ : N.functor.obj a ≅ c) :
    Quotient (isIsomorphicSetoid (EndpointFiber A.projection a)) ≃
      Quotient (isIsomorphicSetoid (EndpointFiber (Grothendieck.forget (P.family A N)) c)) :=
  RepairRule.Table.isoClasses (P.markedEquivalence A N a c δ)

variable {J : Type t} [Category.{z} J] (p : J ⥤ U)

/-- The comparison of sections for any diagram of inputs. The local input
carries its own name and the specified comparison of diagrams. -/
def sectionEquivalence (q : J ⥤ I) (δ : p ⋙ N.functor ≅ q) :
    Sections.Over A.projection p ≌ Sections.Over (Grothendieck.forget (P.family A N)) q := by
  let L := (CategoryTheory.Functor.whiskeringRight J _ _).obj (P.equivalence A N).functor
  let B := (CategoryTheory.Functor.whiskeringRight J _ _).obj N.functor
  let F := (CategoryTheory.Functor.whiskeringRight J _ _).obj A.projection
  let G := (CategoryTheory.Functor.whiskeringRight J _ _).obj
    (Grothendieck.forget (P.family A N))
  let e : L ⋙ G ≅ F ⋙ B := Iso.refl _
  let d := Endpoint.constant B p q δ
  letI := Pullback.isEquivalence L B (𝟭 (Discrete PUnit.{1})) e d
  exact (pullbackMap L B (𝟭 (Discrete PUnit.{1})) e d).asEquivalence

/-- Each original solution at each index maps by the same reading of (22.4). -/
theorem section_obj (q : J ⥤ I) (δ : p ⋙ N.functor ≅ q) (x : Sections.Over A.projection p) :
    ((P.sectionEquivalence A N p q δ).functor.obj x).fst = x.fst ⋙ P.reading A N := rfl

/-- The individual arrows between sections are also read by the total functor. -/
theorem section_map (q : J ⥤ I) (δ : p ⋙ N.functor ≅ q)
    {x y : Sections.Over A.projection p} (f : x ⟶ y) (j : J) :
    ((P.sectionEquivalence A N p q δ).functor.map f).fst.app j =
      (P.reading A N).map (f.fst.app j) := rfl

/-- A transported mark is the image of the original one followed by the
specified change of input names. -/
theorem section_mark (q : J ⥤ I) (δ : p ⋙ N.functor ≅ q) (x : Sections.Over A.projection p)
    (j : J) :
    ((P.sectionEquivalence A N p q δ).functor.obj x).iso.hom.app j =
      N.functor.map (x.iso.hom.app j) ≫ δ.hom.app j :=
  Category.id_comp _

/-- Precomposition by the inverse naming equivalence replaces the index of
a global section without losing any comparison between sections. -/
def renameIndices :
    Sections.Over A.projection (𝟭 U) ≌ Sections.Over A.projection N.inverse := by
  let L := (CategoryTheory.Functor.whiskeringLeft I U A.Total).obj N.inverse
  let B := (CategoryTheory.Functor.whiskeringLeft I U U).obj N.inverse
  let F := (CategoryTheory.Functor.whiskeringRight U _ _).obj A.projection
  let G := (CategoryTheory.Functor.whiskeringRight I _ _).obj A.projection
  let e : L ⋙ G ≅ F ⋙ B := Iso.refl _
  let d := Endpoint.constant B (𝟭 U) N.inverse (Iso.refl _)
  letI := Pullback.isEquivalence L B (𝟭 (Discrete PUnit.{1})) e d
  exact (pullbackMap L B (𝟭 (Discrete PUnit.{1})) e d).asEquivalence

/-- Global sections correspond over the two actual identity diagrams. -/
def globalSections :
    Sections.Over A.projection (𝟭 U) ≌
      Sections.Over (Grothendieck.forget (P.family A N)) (𝟭 I) :=
  (renameIndices A N).trans (P.sectionEquivalence A N N.inverse (𝟭 I) N.counitIso)

/-- The global section produced on a local input reads the global solution at
the corresponding original input. -/
theorem global_obj (x : Sections.Over A.projection (𝟭 U)) (a : I) :
    ((P.globalSections A N).functor.obj x).fst.obj a =
      (P.reading A N).obj (x.fst.obj (N.inverse.obj a)) := rfl

end Presentation

end SHIGURE.Reconstruction.Relative
