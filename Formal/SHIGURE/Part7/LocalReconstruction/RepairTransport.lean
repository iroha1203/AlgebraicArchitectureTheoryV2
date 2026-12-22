import Formal.SHIGURE.Part7.LocalReconstruction.RepairScopeInclusion
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Sections
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Grothendieck
import Mathlib.CategoryTheory.IsomorphismClasses

/-! # Scope-dependent repair fibers and sections after Theorem 22.5

## Implementation notes

Regard all permission sets as a category with arrows the actual
inclusions. The Grothendieck constructions keep the source permission,
the target permission, and the entire comparison over their inclusion.
The total comparison has an explicit inverse on each hom and is surjective
on objects as soon as the label space is inhabited. This realizes the
hypotheses of the comparison in Chapter 20 before passing to any quotient.

For a diagram of permissions on a patch, on an overlap, or on the whole
base, use the marked section category of §20.5. Both the comparison
of each section and its natural identification with the base are retained.
-/

namespace SHIGURE.Reconstruction.RepairRule

open CategoryTheory Quiver SHIGURE.Ariadne ActionData ActionRule

attribute [local instance] ActionRule.output

universe u v w t i j m n s r l o d

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}
  {L : Layout K} {S T : Set L.Candidate} {I : Type l} {J : I → Type o} {W : Type d}

noncomputable section

open SolutionFamily.Sections ConstrainedChanges

namespace Table

variable (H : Frame K R) (L : Layout K)

/-- The local rule tables at all permission levels, with each inclusion retaining the graphs. -/
def localScopes (J : I → Type o) : Set L.Candidate ⥤ Cat where
  obj S := Cat.of (Table H L S J)
  map f := (enlarge H J (leOfHom f)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The physical repair groupoids with the inclusions prescribed in Theorem 11.5. -/
def repairScopes : Set L.Candidate ⥤ Cat where
  obj S := Cat.of (Repair H L S)
  map f := (repairInclusion L H (leOfHom f)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The actual realization equivalence for a specified nonidentity inclusion.
The functorial square with Theorem 11.5 fixes the two endpoints on the nose. -/
def overHom {S T : Set L.Candidate} (i : S ⊆ T) (A : Table H L S J) (B : Table H L T J) :
    ((enlarge H J i).obj A ⟶ B) ≃
      ((repairInclusion L H i).obj ((toPhysical H L S J).obj A) ⟶
        (toPhysical H L T J).obj B) :=
  physicalHoms H L T ((enlarge H J i).obj A) B

/-- Realize one table at its own permission set. -/
def acrossObj (J : I → Type o) (A : Grothendieck (localScopes H L J)) :
    Grothendieck (repairScopes H L) :=
  ⟨A.base, (toPhysical H L A.base J).obj A.fiber⟩

/-- The inverse of each comparison keeps the given base arrow and recovers the graph in
the larger scope. -/
def acrossHom (J : I → Type o) (A B : Grothendieck (localScopes H L J)) :
    (A ⟶ B) ≃ (acrossObj H L J A ⟶ acrossObj H L J B) where
  toFun f := ⟨f.base, overHom H L (leOfHom f.base) A.fiber B.fiber f.fiber⟩
  invFun f := ⟨f.base, (overHom H L (leOfHom f.base) A.fiber B.fiber).symm f.fiber⟩
  left_inv f := by
    refine Grothendieck.ext _ _ ?_ ?_
    · rfl
    exact (Category.id_comp _).trans
      ((overHom H L (leOfHom f.base) A.fiber B.fiber).symm_apply_apply f.fiber)
  right_inv f := by
    refine Grothendieck.ext _ _ ?_ ?_
    · rfl
    exact (Category.id_comp _).trans
      ((overHom H L (leOfHom f.base) A.fiber B.fiber).apply_symm_apply f.fiber)

/-- A composite traverses two included scopes. The identity factors are the transports
in the composite of the Grothendieck construction. -/
theorem overHom_comp {S T U : Set L.Candidate} (i : S ⊆ T) (j : T ⊆ U)
    (A : Table H L S J) (B : Table H L T J) (C : Table H L U J)
    (f : (enlarge H J i).obj A ⟶ B) (g : (enlarge H J j).obj B ⟶ C) :
    overHom H L (i.trans j) A C (𝟙 _ ≫ (enlarge H J j).map f ≫ g) =
      𝟙 _ ≫ (repairInclusion L H j).map (overHom H L i A B f) ≫ overHom H L j B C g := by
  rw [Category.id_comp, Category.id_comp]
  exact (toPhysical H L U J).map_comp ((enlarge H J j).map f) g

/-- Transport of every comparison between varying permission levels. -/
def acrossScopes (J : I → Type o) :
    Grothendieck (localScopes H L J) ⥤ Grothendieck (repairScopes H L) where
  obj := acrossObj H L J
  map := fun {A B} => acrossHom H L J A B
  map_id A := by
    refine Grothendieck.ext _ _ ?_ ?_
    · rfl
    exact (Category.id_comp _).trans ((toPhysical H L A.base J).map_id A.fiber)
  map_comp {A B C} f g := by
    refine Grothendieck.ext _ _ ?_ ?_
    · rfl
    exact (Category.id_comp _).trans
      (overHom_comp H L (leOfHom f.base) (leOfHom g.base) A.fiber B.fiber C.fiber f.fiber g.fiber)

/-- Each actual comparison over the specified permission inclusion has a unique graph. -/
def acrossScopesFullyFaithful (J : I → Type o) : (acrossScopes H L J).FullyFaithful where
  preimage {A B} := (acrossHom H L J A B).symm
  map_preimage {A B} := (acrossHom H L J A B).apply_symm_apply
  preimage_map {A B} := (acrossHom H L J A B).symm_apply_apply

/-- Each physical repair over every permission set is recovered with any prescribed label. -/
theorem acrossScopes_surjective (j : ∀ i, J i) : Function.Surjective (acrossScopes H L J).obj := by
  rintro ⟨S, A⟩
  refine ⟨⟨S, (physicalObjects H L S J).symm (A, j)⟩, ?_⟩
  exact congrArg (fun a : Repair H L S => (⟨S, a⟩ : Grothendieck (repairScopes H L)))
    (congrArg Prod.fst ((physicalObjects H L S J).apply_symm_apply (A, j)))

/-- The total correspondence retains every comparison over a base arrow. -/
theorem acrossScopes_isEquivalence (j : ∀ i, J i) : (acrossScopes H L J).IsEquivalence where
  full := (acrossScopesFullyFaithful H L J).full
  faithful := (acrossScopesFullyFaithful H L J).faithful
  essSurj := ⟨fun A => by
    obtain ⟨a, ha⟩ := acrossScopes_surjective H L j A
    exact ⟨a, ⟨eqToIso ha⟩⟩⟩

/-- The projection to permissions is preserved on the nose. -/
theorem acrossScopes_forget (J : I → Type o) :
    acrossScopes H L J ⋙ Grothendieck.forget (repairScopes H L) =
      Grothendieck.forget (localScopes H L J) := rfl

/-- Equivalence classes are taken only after the full comparison on objects and arrows. -/
def isoClasses {C : Type*} [Category C] {D : Type*} [Category D] (e : C ≌ D) :
    Quotient (isIsomorphicSetoid C) ≃ Quotient (isIsomorphicSetoid D) where
  toFun := Quotient.map e.functor.obj (fun _ _ h => Nonempty.map e.functor.mapIso h)
  invFun := Quotient.map e.inverse.obj (fun _ _ h => Nonempty.map e.inverse.mapIso h)
  left_inv x := Quotient.inductionOn x fun A => Quotient.sound ⟨(e.unitIso.app A).symm⟩
  right_inv y := Quotient.inductionOn y fun B => Quotient.sound ⟨e.counitIso.app B⟩

/-- In particular the original groupoid and the primitive tables have identical classes. -/
def repairClasses (S : Set L.Candidate) (c : W ≃ (∀ i, J i)) (w : W) :
    Quotient (isIsomorphicSetoid (Table H L S J)) ≃
    Quotient (isIsomorphicSetoid (Repair H L S)) :=
  isoClasses (physicalEquivalence c H L S w)

/-- A fixed input has a repair if and only if it has a table, including the inconsistent case. -/
theorem repair_nonempty_iff (S : Set L.Candidate) (j : ∀ i, J i) :
    Nonempty (Table H L S J) ↔ Nonempty (Repair H L S) :=
  ⟨Nonempty.map (toPhysical H L S J).obj,
    Nonempty.map fun a => (physicalObjects H L S J).symm (a, j)⟩

/-- The input identification is retained in every marked fiber of the total categories. -/
def markedFiber (S : Set L.Candidate) (j : ∀ i, J i) :
    EndpointFiber (Grothendieck.forget (localScopes H L J)) S ≌
    EndpointFiber (Grothendieck.forget (repairScopes H L)) S := by
  letI := acrossScopes_isEquivalence H L j
  let e := eqToIso (acrossScopes_forget H L J)
  letI := compareFiber_equivalence (acrossScopes H L J) e S
  exact (compareFiber (acrossScopes H L J) e S).asEquivalence

/-- Nonemptiness comparison also holds with the marked base identification. -/
theorem marked_nonempty_iff (S : Set L.Candidate) (j : ∀ i, J i) :
    Nonempty (EndpointFiber (Grothendieck.forget (localScopes H L J)) S) ↔
    Nonempty (EndpointFiber (Grothendieck.forget (repairScopes H L)) S) :=
  ⟨Nonempty.map (markedFiber H L S j).functor.obj, Nonempty.map (markedFiber H L S j).inverse.obj⟩

/-- Isomorphism classes in each fiber correspond with the markings respected. -/
def markedClasses (S : Set L.Candidate) (j : ∀ i, J i) :
    Quotient (isIsomorphicSetoid (EndpointFiber (Grothendieck.forget (localScopes H L J)) S)) ≃
    Quotient (isIsomorphicSetoid (EndpointFiber (Grothendieck.forget (repairScopes H L)) S)) :=
  isoClasses (markedFiber H L S j)

variable {Z : Type*} [Category Z] (b : Z ⥤ Set L.Candidate)

/-- The Chapter 20 comparison over any input diagram, including the identity of the base. -/
def sections (j : ∀ i, J i) :
    SolutionFamily.Sections.Over (Grothendieck.forget (localScopes H L J)) b ≌
    SolutionFamily.Sections.Over (Grothendieck.forget (repairScopes H L)) b := by
  letI := acrossScopes_isEquivalence H L j
  exact equivalence (acrossScopes H L J) (eqToIso (acrossScopes_forget H L J)) b

/-- The object in each slot of a transported section is the physical repair of that table. -/
theorem section_obj (j : ∀ i, J i)
    (s : SolutionFamily.Sections.Over (Grothendieck.forget (localScopes H L J)) b) (x : Z) :
    (((sections H L b j).functor.obj s).fst.obj x).fiber =
      (toPhysical H L (s.fst.obj x).base J).obj (s.fst.obj x).fiber := rfl

/-- Every comparison of sections is transported componentwise by the same repair functor. -/
theorem section_map (j : ∀ i, J i)
    {s t : SolutionFamily.Sections.Over (Grothendieck.forget (localScopes H L J)) b}
    (f : s ⟶ t) (x : Z) :
    ((sections H L b j).functor.map f).fst.app x =
      (acrossScopes H L J).map (f.fst.app x) := rfl

/-- Existence of a natural section over the specified inputs is preserved and reflected. -/
theorem sections_nonempty_iff (j : ∀ i, J i) :
    Nonempty (SolutionFamily.Sections.Over (Grothendieck.forget (localScopes H L J)) b) ↔
    Nonempty (SolutionFamily.Sections.Over (Grothendieck.forget (repairScopes H L)) b) :=
  ⟨Nonempty.map (sections H L b j).functor.obj, Nonempty.map (sections H L b j).inverse.obj⟩

end Table

end

end SHIGURE.Reconstruction.RepairRule
