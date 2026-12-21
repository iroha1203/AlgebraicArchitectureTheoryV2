import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFibers
import Formal.SHIGURE.Part7.LocalReconstruction.TotalReading

/-! # Changes, fixed identifications and strict replacement (Theorem 22.5)

The object of the arrow category is an unrestricted semantic map.
Its comparisons are isomorphisms of arrows. The fixed part consists of two
actual arrows with the two identity equations, so each direction passes
through the Hom correspondence of the chosen coefficient interpretation.

## Implementation notes

Use the arrow category before passing to the core, so a change can be noninvertible.
Taking arrows in the core instead would restrict the changes themselves to
isomorphisms. The two graph entries of an identification remain separately available
for the tests in Theorem 22.5.
-/

noncomputable section

universe u v w z

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory ConstrainedChanges SemanticChanges

namespace Changes

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]

/-- A fixed identification is represented by forward and backward graphs,
each itself a homomorphism. -/
abbrev Identification (a b : C) :=
  { fg : (a ⟶ b) × (b ⟶ a) // fg.1 ≫ fg.2 = 𝟙 a ∧ fg.2 ≫ fg.1 = 𝟙 b }

/-- The two inverse equations are the complete test for an identification. -/
def identification (a b : C) : (a ≅ b) ≃ Identification a b where
  toFun i := ⟨(i.hom,i.inv),i.hom_inv_id,i.inv_hom_id⟩
  invFun p := ⟨p.val.1,p.val.2,p.property.1,p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (N : C ≌ D)

/-- Local graphs for both directions, with no finiteness requirement. -/
def names (a b : C) :
    (a ≅ b) ≃ Identification (N.functor.obj a) (N.functor.obj b) :=
  N.fullyFaithfulFunctor.isoEquiv.trans (identification _ _)

/-- Both entries in the inverse pair are the images of the original maps under the chosen
model comparison. -/
theorem names_pair {a b : C} (i : a ≅ b) :
    (names N a b i).val = (N.functor.map i.hom,N.functor.map i.inv) := rfl

/-- Endpoint comparisons obey the local square precisely when the two
original homomorphisms obey the native square. -/
theorem square_iff {a b a' b' : C} (f : a ⟶ b) (g : a' ⟶ b') (i : a ≅ a') (j : b ≅ b') :
    (names N a a' i).val.1 ≫ N.functor.map g =
      N.functor.map f ≫ (names N b b' j).val.1 ↔ i.hom ≫ g = f ≫ j.hom := by
  rw [names_pair,names_pair]
  change N.functor.map i.hom ≫ N.functor.map g =
    N.functor.map f ≫ N.functor.map j.hom ↔ _
  rw [← N.functor.map_comp,← N.functor.map_comp]
  exact N.functor.map_injective.eq_iff

/-- Take the core after applying the unrestricted arrow equivalence. -/
def all : ChangeGroupoid C ≌ ChangeGroupoid D :=
  (CategoryTheory.Functor.mapArrowEquivalence N).core

/-- The equivalence on changes acts by the original postcomposition on each arrow. -/
theorem all_functor : (all N).functor = mapChanges N.functor := rfl

/-- Both endpoints retain the complete isomorphism specified as a mark. -/
def cell (F : C ⥤ D) (p : EndpointChoice) :
    mapChanges F ⋙ p.functor D ≅ p.functor C ⋙ F.core := by
  cases p <;> exact Iso.refl _

variable (F : C ⥤ D) (p : EndpointChoice) (a : ModelGroupoid C)

/-- Reading a marked semantic arrow. -/
def fixed : EndpointFiber (p.functor C) a ⥤ EndpointFiber (p.functor D) (F.core.obj a) :=
  endpointFiberMap (mapChanges F) F.core (cell F p) a _ (Iso.refl _)

/-- Apply Construction 8.8 to the given model equivalence and either endpoint projection. -/
theorem fixed_isEquivalence :
    (fixed N.functor p a).IsEquivalence := by
  letI : (mapChanges N.functor).IsEquivalence := (all N).isEquivalence_functor
  letI : N.functor.core.IsEquivalence := N.core.isEquivalence_functor
  exact Endpoint.isEquivalence _ _ (cell N.functor p) a _ _

/-- Forgetting the identification after reading retains the original change under the
functor. -/
theorem fixed_obj (x : EndpointFiber (p.functor C) a) :
    ((fixed F p a).obj x).fst = (mapChanges F).obj x.fst := rfl

/-- The strict replacement uses the inverse graph at the source and the
forward graph at the target. It commutes with every coefficient functor. -/
theorem strictify (x : EndpointFiber (p.functor C) a) :
    strictifyChange p (F.core.obj a) ((fixed F p a).obj x) =
      (mapChanges F).obj (strictifyChange p a x) := by
  cases p
  · change SemanticChanges.change D (((fixed F .source a).obj x).iso.hom.iso.inv ≫
      F.map x.fst.of.hom) = change D (F.map (x.iso.hom.iso.inv ≫ x.fst.of.hom))
    congr 1
    change (𝟙 _ ≫ F.core.map x.iso.hom ≫ 𝟙 _).iso.inv ≫ F.map x.fst.of.hom = _
    rw [Category.id_comp,Category.comp_id,F.map_comp]
    rfl
  · change SemanticChanges.change D (F.map x.fst.of.hom ≫
      ((fixed F .target a).obj x).iso.hom.iso.hom) = change D (F.map (x.fst.of.hom ≫ x.iso.hom.iso.hom))
    congr 1
    change F.map x.fst.of.hom ≫ (𝟙 _ ≫ F.core.map x.iso.hom ≫ 𝟙 _).iso.hom = _
    rw [Category.id_comp,Category.comp_id,F.map_comp]
    rfl

/-- The original model semantics, including the interpretation component. -/
def native : ChangeGroupoid TotalModel.{u} ≌ ChangeGroupoid Translated.Total.{u} :=
  all (Cat.equivOfIso Translated.totalIso)

/-- No invertibility assumption is made on the change or its interpretation. -/
theorem native_change {A B : TotalModel.{u}} (f : A ⟶ B) :
    (native.functor.obj (change _ f)).of.hom = Translated.homEquiv A B f ∧
    (native.functor.obj (change _ f)).of.hom.base = f.base := ⟨rfl,rfl⟩

end Changes

end SHIGURE.Reconstruction.Relative
