import Formal.SHIGURE.Part7.LocalReconstruction.NativeReconstruction
import Formal.SHIGURE.Part7.LocalReconstruction.Restrictions

/-! # Reconstruction with a prescribed reduct (Construction 22.1, Theorem 22.2)

## Implementation notes

The object condition is equality of the actual selected tables.
The arrow condition fixes the corresponding components pointwise, including
the transports along carrier equalities. Thus this is a restricted class of
arrows even when every object has the same fixed data. It applies to the
extended theory itself whenever observations or named choices are present.
-/

universe u

namespace SHIGURE.Reconstruction

open CategoryTheory

/-- A local object with every slot of the specified subsignature fixed. -/
structure Fixed (T : Theory.{u}) {σ : Signature.{u}}
    (n : Subsignature σ T.signature) (M : Structure σ) where
  /-- The local object on the whole signature. -/
  ambient : LocalModel T
  /-- The smaller signature has exactly the prescribed carriers and tables. -/
  fixed : ambient.reduct n.val = Raw.read M

namespace Fixed

variable {T : Theory.{u}} {σ : Signature.{u}} {n : Subsignature σ T.signature}
  {M : Structure σ} {a b c : Fixed T n M} {A B : FixedModel T n M}

/-- Fixed sorts are identified without choosing isomorphisms. -/
theorem carrier_eq (a : Fixed T n M) (s : σ.SortType) :
    a.ambient.carrier (n.val.onSort s) = M.carrier s :=
  congrArg (fun x => x.carrier s) a.fixed

/-- Comparison graphs act identically on the designated sorts. -/
structure Hom (a b : Fixed T n M) where
  /-- All finite pair tables on every sort. -/
  arrow : a.ambient ⟶ b.ambient
  /-- The graph at each fixed sort is the transported diagonal. -/
  fixes : ∀ s (x : a.ambient.carrier (n.val.onSort s)),
    arrow.table.apply (n.val.onSort s) x = cast ((a.carrier_eq s).trans (b.carrier_eq s).symm) x

/-- No extra comparison information is carried by a proof of the fixing condition. -/
@[ext] theorem Hom.ext {f g : Hom a b} (e : f.arrow = g.arrow) : f = g := by
  cases f
  cases g
  cases e
  rfl

/-- The original diagonal and relational composite preserve the fixed subgraphs. -/
instance category : Category.{u} (Fixed T n M) where
  Hom := Hom
  id a := ⟨𝟙 a.ambient, fun _ _ => LocalModel.id_apply _ _ _⟩
  comp f g := ⟨f.arrow ≫ g.arrow, by
    intro s x
    rw [LocalModel.comp_apply, f.fixes s, g.fixes s, cast_cast]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- Forget the fixing requirements on local objects and local arrows. -/
def forget : Fixed T n M ⥤ LocalModel T where
  obj a := a.ambient
  map f := f.arrow

/-- Theorem 22.2. Reading a fixed model passes the local test on every slot. -/
def read (A : FixedModel T n M) : Fixed T n M :=
  ⟨LocalModel.read A.model, (LocalModel.reduct_read _ _).trans (congrArg Raw.read A.fixed)⟩

/-- Recover a model with the specified structure, including all its operations. -/
noncomputable def assemble (a : Fixed T n M) : FixedModel T n M :=
  ⟨a.ambient.assemble, (LocalModel.reduct_eq_iff _ _ _).mp a.fixed⟩

/-- An arrow of fixed models reads as a comparison fixing the local components. -/
def readHom (f : A ⟶ B) : read A ⟶ read B :=
  show Hom (read A) (read B) from
  ⟨LocalModel.readHom (FixedModel.Hom.modelHom f),
    fun s x => (LocalModel.readHom_apply _ _ _).trans (FixedModel.Hom.fixes f s x)⟩

/-- The assembled map fixes every prescribed element. -/
noncomputable def assembleHom (f : a ⟶ b) : a.assemble ⟶ b.assemble :=
  FixedModel.Hom.mk (LocalModel.assembleHom f.arrow) f.fixes

/-- The object round trip in the native fixed category. -/
@[simp] theorem assemble_read (A : FixedModel T n M) : (read A).assemble = A :=
  same (LocalModel.assemble_read A.model)
where
  same {X Y : FixedModel T n M} (e : X.model = Y.model) : X = Y := by
    cases X; cases Y; cases e; rfl

/-- The object round trip in the local fixed category. -/
@[simp] theorem read_assemble (a : Fixed T n M) : read a.assemble = a :=
  same (LocalModel.read_assemble a.ambient)
where
  same {x y : Fixed T n M} (e : x.ambient = y.ambient) : x = y := by
    cases x; cases y; cases e; rfl

variable (T) (n) (M)

/-- Construction 22.1 on the fixed-data category. -/
def reading : FixedModel T n M ⥤ Fixed T n M where
  obj := read
  map := readHom
  map_id A := Hom.ext ((LocalModel.reading T).map_id A.model)
  map_comp f g := Hom.ext ((LocalModel.reading T).map_comp
    (FixedModel.Hom.modelHom f) (FixedModel.Hom.modelHom g))

/-- Assembly on the fixed-data category uses only the given local graph tables. -/
noncomputable def assembly : Fixed T n M ⥤ FixedModel T n M where
  obj := assemble
  map := assembleHom
  map_id a := FixedModel.Hom.ext ((LocalModel.assembly T).map_id a.ambient)
  map_comp f g := FixedModel.Hom.ext ((LocalModel.assembly T).map_comp f.arrow g.arrow)

/-- Theorem 22.2. The fixed model and its actual fixed arrows are recovered. -/
theorem reading_assembly : reading T n M ⋙ assembly T n M = 𝟭 _ := by
  refine CategoryTheory.Functor.ext assemble_read ?_
  intro A B f
  let U : FixedModel T n M ⥤ Model T := FixedModel.forget
  apply U.map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  apply Model.hom_ext
  intro s x
  rw [Model.comp_apply, Model.comp_apply, Model.eqToHom_apply, Model.eqToHom_apply]
  exact LocalModel.readHom_apply (U.map f) s x

/-- Theorem 22.2. Reconstruction neither adds choices nor loses comparison graphs. -/
theorem assembly_reading : assembly T n M ⋙ reading T n M = 𝟭 _ := by
  refine CategoryTheory.Functor.ext read_assemble ?_
  intro a b f
  let U : Fixed T n M ⥤ LocalModel T := forget
  have inj {x y : Fixed T n M} : Function.Injective (U.map (X := x) (Y := y)) :=
    fun _ _ h => Hom.ext h
  apply inj
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  apply LocalModel.hom_ext
  intro s x
  rw [LocalModel.comp_apply, LocalModel.comp_apply, LocalModel.eqToHom_apply, LocalModel.eqToHom_apply]
  exact LocalModel.readHom_apply (LocalModel.assembleHom f.arrow) s x

/-- Theorem 22.2 for arbitrary fixed data, in particular for a fixed observation vocabulary. -/
noncomputable def modelIso : Cat.of (FixedModel T n M) ≅ Cat.of (Fixed T n M) where
  hom := (reading T n M).toCatHom
  inv := (assembly T n M).toCatHom
  hom_inv_id := congrArg CategoryTheory.Functor.toCatHom (reading_assembly T n M)
  inv_hom_id := congrArg CategoryTheory.Functor.toCatHom (assembly_reading T n M)

variable {T n M}

/-- Equation (22.2) on the restricted Hom, without extending to the whole ambient Hom. -/
noncomputable def homEquiv (A B : FixedModel T n M) : (A ⟶ B) ≃ (read A ⟶ read B) :=
  (Cat.equivOfIso (modelIso T n M)).fullyFaithfulFunctor.homEquiv

/-- This equivalence reads precisely the given graph on each sort. -/
theorem homEquiv_apply (f : A ⟶ B) : homEquiv A B f = readHom f := rfl

end Fixed
end SHIGURE.Reconstruction
