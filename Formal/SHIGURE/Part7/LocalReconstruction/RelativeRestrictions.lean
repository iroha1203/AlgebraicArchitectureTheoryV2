import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFamilyMap
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.BaseChange

/-! # Restriction and coefficient transport of the reading (Theorem 22.5)

A functor into the joint base specifies the retained inputs. A natural
transformation between such specifications is the arrow of contexts or
coefficients. The original factorization in Construction 20.5 determines
the comparison on each object and every solution arrow.

## Implementation notes

Use factorization in the total category of Construction 20.5 to compare restriction
before and after reading. An equality of transports would require strict preservation
of chosen lifts. The natural isomorphism instead records both routes and their unit
and composition laws.
-/

noncomputable section

universe b h v u w z d e l n

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily

namespace FamilyMap

variable {U : Type b} [Category.{h} U]
  {F : Pseudofunctor (LocallyDiscrete U) Cat.{v,u}}
  {G : Pseudofunctor (LocallyDiscrete U) Cat.{z,w}}
  (A : FamilyComparison F G)
  {I : Type d} [Category.{e} I] {J : Type l} [Category.{n} J]
  (i : I ⥤ U)

/-- Read a comparison at the chosen inputs, retaining its actual input
arrow even when restricting along a nonfaithful functor. -/
def restricted :
    Grothendieck (along F i) ⥤ Grothendieck (along G i) where
  obj x := ⟨x.base,(A.app (i.obj x.base)).obj x.fiber⟩
  map f := ⟨f.base,((total A).map ((includeAlong F i).map f)).fiber⟩
  map_id x := by
    refine along_hom_ext G i ?baseEq ?_
    case baseEq => rfl
    change (total A).map ((includeAlong F i).map (𝟙 x)) = _
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := by
    refine along_hom_ext G i ?baseEq ?_
    case baseEq => rfl
    change (total A).map ((includeAlong F i).map (f ≫ g)) = _
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    rfl

/-- Forgetting the restriction after reading agrees with reading the included solution. -/
theorem restriction : restricted A i ⋙ includeAlong G i = includeAlong F i ⋙ total A := rfl

/-- In the restricted family the total reading preserves its projection to the retained
inputs. -/
theorem restricted_projection :
    restricted A i ⋙ Grothendieck.forget (along G i) = Grothendieck.forget (along F i) := rfl

section Equivalence

variable [∀ a : U, (A.app a).IsEquivalence]

/-- Restriction preserves the entire Hom correspondence. -/
def restrictedFullyFaithful : (restricted A i).FullyFaithful where
  preimage {x y} f := ⟨f.base,((fullyFaithful A).preimage
    (X := (includeAlong F i).obj x) (Y := (includeAlong F i).obj y)
      ((includeAlong G i).map f)).fiber⟩
  map_preimage {x y} f := by
    refine along_hom_ext G i ?baseEq ?_
    case baseEq => rfl
    exact (fullyFaithful A).map_preimage (X := (includeAlong F i).obj x)
      (Y := (includeAlong F i).obj y) ((includeAlong G i).map f)
  preimage_map f := by
    refine along_hom_ext F i ?baseEq ?_
    case baseEq => rfl
    exact (fullyFaithful A).preimage_map ((includeAlong F i).map f)

/-- Restriction preserves the total equivalence supplied by Theorem 22.5. -/
theorem restricted_isEquivalence : (restricted A i).IsEquivalence where
  full := (restrictedFullyFaithful A i).full
  faithful := (restrictedFullyFaithful A i).faithful
  essSurj := ⟨fun y => ⟨⟨y.base,(A.app (i.obj y.base)).objPreimage y.fiber⟩,
    ⟨(atInput (along G i) y.base).mapIso
      ((A.app (i.obj y.base)).objObjPreimageIso y.fiber)⟩⟩⟩

end Equivalence

variable [∀ a : U, IsGroupoid (F.obj ⟨a⟩)] [∀ a : U, IsGroupoid (G.obj ⟨a⟩)]
  {i : I ⥤ U} {j : J ⥤ U} (K : I ⥤ J) (s : i ⟶ K ⋙ j)

/-- The vertical comparison from changing the read object to reading the
changed object. The factorization uses a lift of the specified arrow. -/
def change (x : Grothendieck (along F i)) :
    (coefficientChange G K s).obj ((restricted A i).obj x) ⟶
      (restricted A j).obj ((coefficientChange F K s).obj x) :=
  factorAlong G j (changeLift G K s ((restricted A i).obj x))
    ((total A).map (changeLift F K s x)) (𝟙 (K.obj x.base)) (by
      change s.app x.base ≫ j.map (𝟙 (K.obj x.base)) = s.app x.base
      rw [j.map_id]
      exact Category.comp_id _)

/-- After passing to the target context the comparison is vertical over the selected input. -/
theorem change_base (x : Grothendieck (along F i)) :
    (change A K s x).base = 𝟙 (K.obj x.base) := rfl

/-- The two lifts of the specified context change are related by the factor obtained from
Construction 20.5. -/
theorem change_square (x : Grothendieck (along F i)) :
    changeLift G K s ((restricted A i).obj x) ≫ (includeAlong G j).map (change A K s x) =
      (total A).map (changeLift F K s x) :=
  comp_factorAlong G j _ _ _ _

/-- Uniqueness of the comparison of two chosen lifts supplies its inverse at each input. -/
instance change_isIso (x : Grothendieck (along F i)) : IsIso (change A K s x) := by
  letI : ∀ a : J, IsGroupoid ((along G j).obj ⟨a⟩) :=
    fun a => inferInstanceAs (IsGroupoid (G.obj ⟨j.obj a⟩))
  letI : IsIso (change A K s x).base := inferInstanceAs (IsIso (𝟙 (K.obj x.base)))
  exact isIso_of_base _

/-- The actual coefficient square on all objects and arrows of the
restricted total category. The coefficient map can be noninvertible. -/
def changeIso :
    restricted A i ⋙ coefficientChange G K s ≅ coefficientChange F K s ⋙ restricted A j :=
  NatIso.ofComponents (fun x => asIso (change A K s x)) (by
    intro x y f
    change changeArrow G K s ((restricted A i).map f) ≫ change A K s y =
      change A K s x ≫ (restricted A j).map (changeArrow F K s f)
    apply cancel_along G j (changeLift G K s ((restricted A i).obj x))
    · change K.map f.base ≫ 𝟙 _ = 𝟙 _ ≫ K.map f.base
      rw [Category.id_comp,Category.comp_id]
    · rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
        ← Category.assoc,changeArrow_square,Category.assoc,change_square,
        ← Category.assoc,change_square]
      change (total A).map ((includeAlong F i).map f) ≫ (total A).map (changeLift F K s y) =
        (total A).map (changeLift F K s x) ≫
          (total A).map ((includeAlong F j).map (changeArrow F K s f))
      rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,
        changeArrow_square])

end FamilyMap

end SHIGURE.Reconstruction.Relative
