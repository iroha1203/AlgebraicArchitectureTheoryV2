import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelTables

/-! # Rectangular linear comparisons of the affine polynomial data

## Implementation notes

A comparison first has one local linear graph per sort. The preservation
tests are literal equations on the input tuples of every algebra. Extend
the carrier maps by scalars and compare the equations through the
assignment equivalence. Full faithfulness of tilde then recovers all the
original sheaf arrows, including arrows between different rank profiles.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory PolynomialRealizations ModuleGraphs

noncomputable section

variable {R : Type u} [CommRing R]

/-- The primitive comparison criterion written on the typed assignments of Part 3. -/
theorem Primitive.assignment_iff {ι : Type u} {M N : ι → ModuleCat.{u} R}
    [∀ t, Module.Finite R (M t)] [∀ t, Module.Projective R (M t)]
    [∀ t, Module.Finite R (N t)] [∀ t, Module.Projective R (N t)]
    {Γ : List ι} {s : ι} (G : Primitive M Γ s) (H : Primitive N Γ s) (k : ∀ t, M t ⟶ N t) :
    (∀ (A : CommAlgCat.{u} R) (x : Arguments M Γ A),
      (k s).hom.baseChange A (G.app A x) =
        H.app A (x.map fun t => (k t).hom.baseChange A)) ↔
    ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of R))
      (x : Assignment (fun t => ModulePoint (sheaf (M t)) g) Γ),
      G.toSheaf.app Y g ((polynomialInputPointEquiv (fun t => sheaf (M t)) Γ g).symm x) ≫
          (Scheme.Modules.pullback g).map ((tilde.functor (.of R)).map (k s)) =
        H.toSheaf.app Y g ((polynomialInputPointEquiv (fun t => sheaf (N t)) Γ g).symm
          (x.map fun t z => z ≫ (Scheme.Modules.pullback g).map
            ((tilde.functor (.of R)).map (k t)))) := by
  rw [G.square_iff H k]
  have encode (Y : Scheme.{u}) (g : Y ⟶ Spec (.of R))
      (x : Assignment (fun t => ModulePoint (sheaf (M t)) g) Γ) :
      (polynomialInputPointEquiv (fun t => sheaf (M t)) Γ g).symm x ≫
          (Scheme.Modules.pullback g).map
            (polynomialInputModuleMap (fun t => (tilde.functor (.of R)).map (k t)) Γ) =
        (polynomialInputPointEquiv (fun t => sheaf (N t)) Γ g).symm
          (x.map fun t z => z ≫ (Scheme.Modules.pullback g).map
            ((tilde.functor (.of R)).map (k t))) := by
    apply (polynomialInputPointEquiv (fun t => sheaf (N t)) Γ g).injective
    rw [polynomialInputPointEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  constructor
  · intro h Y g x
    rw [← encode]
    exact h Y g _
  · intro h Y g x
    obtain ⟨z, rfl⟩ := (polynomialInputPointEquiv (fun t => sheaf (M t)) Γ g).symm.surjective x
    rw [encode]
    exact h Y g z

namespace ModelTable

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {A B C : ModelTable R T}

/-- All families of maps of the original module tables. -/
abbrev Components (A B : ModelTable R T) := ∀ s, A.data.modules s ⟶ B.data.modules s

namespace Components

/-- Assemble every linear comparison independently. -/
def linear (k : Components A B) (s) : A.data.carrier s ⟶ B.data.carrier s :=
  (Local.assembly R).map (k s)

/-- At the level of raw linear families the entire arrow space is recovered. -/
def equiv (A B : ModelTable R T) :
    Components A B ≃ LocallyFreePolynomialModels.CarrierMaps A.assemble B.assemble :=
  Equiv.piCongrRight fun s =>
    ((Local.fullyFaithful R).homEquiv (X := A.data.modules s) (Y := B.data.modules s)).trans
      ((tilde.fullyFaithfulFunctor (R := .of R)).homEquiv
        (X := A.data.carrier s) (Y := B.data.carrier s))

/-- Read each linear comparison at a scalar algebra. -/
def app (k : Components A B) (S : Type u) [CommRing S] [Algebra R S] :
    ∀ s, (A.evaluate S).obj.carrier s → (B.evaluate S).obj.carrier s :=
  fun s => (k.linear s).hom.baseChange S

/-- Preserving the algebra tables of all totals is equivalent to the total operation equations of Part 3. -/
theorem total_iff (k : Components A B) (f : T.signature.Total) :
    (∀ (S : CommAlgCat.{u} R) (x : Assignment (A.evaluate S).obj.carrier
      (T.signature.totalArity f).inputs),
      k.app S _ ((A.evaluate S).obj.total f x) = (B.evaluate S).obj.total f (x.map (k.app S))) ↔
    ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of R))
      (x : Assignment (A.assemble.str.toStructure Y g).carrier (T.signature.totalArity f).inputs),
      (A.assemble.str.toStructure Y g).total f x ≫
          (Scheme.Modules.pullback g).map (equiv A B k _) =
        (B.assemble.str.toStructure Y g).total f (x.map ((equiv A B k).eval Y g)) :=
  Primitive.assignment_iff (M := A.data.carrier) (N := B.data.carrier)
    (A.data.total f) (B.data.total f) k.linear

/-- The marked output equations are preserved and reflected at their actual arities. -/
theorem quantity_iff (k : Components A B) (q : T.signature.Quantity) :
    (∀ (S : CommAlgCat.{u} R) (x : Assignment (A.evaluate S).obj.carrier
      (T.signature.quantityArity q).inputs),
      k.app S _ ((A.evaluate S).obj.quantity q x) =
        (B.evaluate S).obj.quantity q (x.map (k.app S))) ↔
    ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of R))
      (x : Assignment (A.assemble.str.toStructure Y g).carrier
        (T.signature.quantityArity q).inputs),
      (A.assemble.str.toStructure Y g).quantity q x ≫
          (Scheme.Modules.pullback g).map (equiv A B k _) =
        (B.assemble.str.toStructure Y g).quantity q (x.map ((equiv A B k).eval Y g)) :=
  Primitive.assignment_iff (M := A.data.carrier) (N := B.data.carrier)
    (A.data.quantity q) (B.data.quantity q) k.linear

end Components

/-- Local arrows only use linear graphs and the original primitive preservation tests. -/
@[ext] structure Hom (A B : ModelTable R T) where
  /-- Independent linear graph on every original carrier. -/
  maps : Components A B
  /-- Every ordinary operation commutes on every algebra test. -/
  total_comm (f : T.signature.Total) (S : CommAlgCat.{u} R)
      (x : Assignment (A.evaluate S).obj.carrier (T.signature.totalArity f).inputs) :
    maps.app S _ ((A.evaluate S).obj.total f x) = (B.evaluate S).obj.total f (x.map (maps.app S))
  /-- Every marked output commutes on every algebra test. -/
  quantity_comm (q : T.signature.Quantity) (S : CommAlgCat.{u} R)
      (x : Assignment (A.evaluate S).obj.carrier (T.signature.quantityArity q).inputs) :
    maps.app S _ ((A.evaluate S).obj.quantity q x) =
      (B.evaluate S).obj.quantity q (x.map (maps.app S))

namespace Hom

/-- All preservation equations on actual scheme tests follow from their algebra versions. -/
def assemble (H : Hom A B) : A.assemble ⟶ B.assemble where
  onSort := Components.equiv A B H.maps
  total_comm Y g f := ((H.maps.total_iff f).mp (H.total_comm f)) Y g
  quantity_comm Y g q := ((H.maps.quantity_iff q).mp (H.quantity_comm q)) Y g

/-- Restrict every linear sheaf comparison to its graph on the original module. -/
def read (H : A.assemble ⟶ B.assemble) : Hom A B where
  maps := (Components.equiv A B).symm H.onSort
  total_comm f := by
    apply (Components.total_iff _ f).mpr
    rw [Equiv.apply_symm_apply]
    exact fun Y g => H.total_comm Y g f
  quantity_comm q := by
    apply (Components.quantity_iff _ q).mpr
    rw [Equiv.apply_symm_apply]
    exact fun Y g => H.quantity_comm Y g q

/-- Simp cancels assembly after reading and leaves the morphism of sheaf models. -/
@[simp] theorem assemble_read (H : A.assemble ⟶ B.assemble) : (read H).assemble = H :=
  LocallyFreePolynomialModels.Hom.ext ((Components.equiv A B).apply_symm_apply _)

/-- Simp cancels reading after assembly and leaves the local linear comparison graphs. -/
@[simp] theorem read_assemble (H : Hom A B) : read H.assemble = H :=
  Hom.ext ((Components.equiv A B).symm_apply_apply _)

/-- Theorem 22.2a(3). Full Hom recovery at arbitrary affine endpoints. -/
def equiv (A B : ModelTable R T) : Hom A B ≃ (A.assemble ⟶ B.assemble) :=
  ⟨assemble, read, read_assemble, assemble_read⟩

/-- The identity is read on all original carriers. -/
def identity (A : ModelTable R T) : Hom A A := read (𝟙 A.assemble)

/-- The composite is read on the actual intermediate carrier. -/
def comp (H : Hom A B) (K : Hom B C) : Hom A C := read (H.assemble ≫ K.assemble)

/-- Simp reduces assembly of a local identity to the identity on sheaf models. -/
@[simp] theorem assemble_identity (A : ModelTable R T) : (identity A).assemble = 𝟙 A.assemble :=
  assemble_read _

/-- Simp moves assembly inside composition, yielding the composite of morphisms of sheaf models. -/
@[simp] theorem assemble_comp (H : Hom A B) (K : Hom B C) :
    (H.comp K).assemble = H.assemble ≫ K.assemble := assemble_read _

end Hom

/-- Composition and identities on all algebra-test models and all their linear tables. -/
instance modelTableCategory : Category (ModelTable R T) where
  Hom := Hom
  id := Hom.identity
  comp := Hom.comp
  id_comp H := by
    apply (Hom.equiv _ _).injective
    change (Hom.comp (Hom.identity _) H).assemble = H.assemble
    rw [Hom.assemble_comp, Hom.assemble_identity, Category.id_comp]
  comp_id H := by
    apply (Hom.equiv _ _).injective
    change (Hom.comp H (Hom.identity _)).assemble = H.assemble
    rw [Hom.assemble_comp, Hom.assemble_identity, Category.comp_id]
  assoc H K L := by
    apply (Hom.equiv _ _).injective
    change ((H.comp K).comp L).assemble = (H.comp (K.comp L)).assemble
    simp only [Hom.assemble_comp, Category.assoc]

/-- Assembly in the original scheme model category. -/
def assembly (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    ModelTable R T ⥤ LocallyFreePolynomialModels (Spec (.of R)) T where
  obj := assemble
  map H := Hom.assemble H
  map_id := Hom.assemble_identity
  map_comp := Hom.assemble_comp

/-- Assembly is fully faithful with an explicit inverse on all maps. -/
def fullyFaithful (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    (assembly R T).FullyFaithful where
  preimage := Hom.read
  map_preimage := Hom.assemble_read
  preimage_map := Hom.read_assemble

end ModelTable

end

end SHIGURE.Reconstruction.ProjectiveTests
