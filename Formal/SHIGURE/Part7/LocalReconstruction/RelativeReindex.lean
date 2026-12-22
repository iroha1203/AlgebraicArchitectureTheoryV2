import Formal.SHIGURE.Part6.ObservationSufficiency.Family.BaseChange

/-! # Reading the category of inputs (Theorem 22.5)

To read an input over an equivalent base we push along the unit at that
input. Base arrows are sent by the specified reading functor. The square
over the unit determines each comparison uniquely by Construction 20.5.
Only input isomorphisms, never general coefficient arrows, are inverted.

## Implementation notes

A choice of equivalent input names need not be strictly inverse. Transport the
solution along the unit and determine its map by the factorization in Construction
20.5. Substituting equal names would have imposed a strictness assumption outside
Theorem 22.5.
-/

noncomputable section

universe b h v u d e

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Pseudofunctor SolutionFamily

namespace Reindex

variable {U : Type b} [Category.{h} U] {I : Type d} [Category.{e} I]
  (F : Pseudofunctor (LocallyDiscrete U) Cat.{v,u}) (i : I ⥤ U)

/-- Reindexing reflects comparisons when it reflects their base arrows. -/
theorem faithful [i.Faithful] : (includeAlong F i).Faithful where
  map_injective eq := along_hom_ext F i
    (i.map_injective (congrArg (fun f => f.base) eq)) eq

/-- Lifting a specified base arrow leaves just the given fiber comparison,
with the equality transport of the base projection. -/
theorem full [i.Full] : (includeAlong F i).Full where
  map_surjective {x y} f := by
    let e := i.map_preimage f.base
    refine ⟨⟨i.preimage f.base, eqToHom (congrArg (fun τ : i.obj x.base ⟶ i.obj y.base =>
      (F.map τ.toLoc).toFunctor.obj x.fiber) e) ≫ f.fiber⟩, ?_⟩
    exact SolutionFamily.hom_ext e rfl

variable [∀ a : U, IsGroupoid (F.obj ⟨a⟩)]

/-- The comparison from a family indexed by another presentation of the
same base retains all objects up to explicit input transport. -/
theorem inclusion [i.IsEquivalence] : (includeAlong F i).IsEquivalence where
  full := full F i
  faithful := faithful F i
  essSurj := ⟨fun x =>
    ⟨⟨i.objPreimage x.base,(push x (i.objObjPreimageIso x.base).inv).fiber⟩,
      ⟨(pushIso x (i.objObjPreimageIso x.base).symm).symm⟩⟩⟩

variable (N : U ≌ I)

/-- Reading the input and pushing the original solution along the change
of name needed after reassembly. -/
def obj (x : Grothendieck F) : Grothendieck (along F N.inverse) :=
  ⟨N.functor.obj x.base,(push x (N.unitIso.hom.app x.base)).fiber⟩

/-- An isomorphism of input names induces an isomorphism to the chosen pushforward solution. -/
def lift (x : Grothendieck F) :
    x ≅ (includeAlong F N.inverse).obj (obj F N x) := pushIso x (N.unitIso.app x.base)

/-- The comparison over the *given* reading of the input arrow. -/
def arrow {x y : Grothendieck F} (f : x ⟶ y) : obj F N x ⟶ obj F N y :=
  factorAlong F N.inverse (lift F N x).hom (f ≫ (lift F N y).hom) (N.functor.map f.base)
    (N.unitIso.hom.naturality f.base).symm

/-- The comparison recovered by factorization commutes with the two chosen lifts over the
unit. -/
theorem square {x y : Grothendieck F} (f : x ⟶ y) :
    (lift F N x).hom ≫ (includeAlong F N.inverse).map (arrow F N f) =
      f ≫ (lift F N y).hom :=
  comp_factorAlong F N.inverse _ _ _ _

/-- The base-reading comparison of the entire family. -/
def reading : Grothendieck F ⥤ Grothendieck (along F N.inverse) where
  obj := obj F N
  map := arrow F N
  map_id x := by
    apply cancel_along F N.inverse (lift F N x).hom (N.functor.map_id x.base)
    rw [square,Category.id_comp,CategoryTheory.Functor.map_id,Category.comp_id]
  map_comp {x y z} f g := by
    apply cancel_along F N.inverse (lift F N x).hom (N.functor.map_comp f.base g.base)
    rw [square,CategoryTheory.Functor.map_comp,← Category.assoc,square,
      Category.assoc,Category.assoc,square]

/-- After changing names, the total projection is the original one followed by the input
functor. -/
theorem projection :
    reading F N ⋙ Grothendieck.forget (along F N.inverse) =
      Grothendieck.forget F ⋙ N.functor := rfl

/-- The round trip is natural on every comparison between fibers. -/
def unit : 𝟭 (Grothendieck F) ≅ reading F N ⋙ includeAlong F N.inverse :=
  NatIso.ofComponents (lift F N) (fun f => (square F N f).symm)

/-- The total category is recovered over the stipulated input equivalence. -/
theorem isEquivalence : (reading F N).IsEquivalence := by
  letI := inclusion F N.inverse
  letI := CategoryTheory.Functor.isEquivalence_of_iso (unit F N)
  exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (includeAlong F N.inverse)

end Reindex

end SHIGURE.Reconstruction.Relative
