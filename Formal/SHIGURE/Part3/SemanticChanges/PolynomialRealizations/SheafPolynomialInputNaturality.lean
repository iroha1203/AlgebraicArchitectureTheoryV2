import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputs

/-! # Naturality of the actual finite polynomial input

Each carrier map acts on every original argument position by the categorical
coproduct map. The point equivalence reads this action componentwise and
commutes with arbitrary test-scheme pullback.

## Implementation notes

The coproduct-to-product comparison is identified by its matrix entries.
The projection formulas then reduce naturality to actual module maps and
the existing pullback composition comparison. No tensor input is used.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent

variable {X : Scheme.{u}} {S : Type u}

/-- The projection from a finite module coproduct to one specified summand. -/
def inputCoproductProjection {I : Type u} [Finite I]
    (A : I → X.Modules) (i : I) : (∐ A) ⟶ A i := by
  letI : HasBiproduct A := HasBiproduct.of_hasCoproduct _
  exact (biproductIso A).inv ≫ Pi.π A i

/-- The matching inclusion and finite coproduct projection compose to the identity. -/
private theorem inputCoproductProjection_self {I : Type u} [Finite I]
    (A : I → X.Modules) (i : I) :
    Sigma.ι A i ≫ inputCoproductProjection A i = 𝟙 (A i) := by
  letI : HasBiproduct A := HasBiproduct.of_hasCoproduct _
  simp [inputCoproductProjection, biproductIso, Category.assoc]

/-- Distinct finite coproduct positions have zero off-diagonal projection. -/
private theorem inputCoproductProjection_ne {I : Type u} [Finite I]
    (A : I → X.Modules) {i j : I} (h : i ≠ j) :
    Sigma.ι A i ≫ inputCoproductProjection A j = 0 := by
  letI : HasBiproduct A := HasBiproduct.of_hasCoproduct _
  simp [inputCoproductProjection, biproductIso, Category.assoc, h]

/-- Componentwise maps commute with the finite coproduct projections. -/
private theorem inputCoproductProjection_map {I : Type u} [Finite I]
    {A B : I → X.Modules} (h : ∀ i, A i ⟶ B i) (j : I) :
    Limits.Sigma.map h ≫ inputCoproductProjection B j =
      inputCoproductProjection A j ≫ h j := by
  classical
  apply Sigma.hom_ext
  intro i
  by_cases hij : i = j
  · subst i
    rw [← Category.assoc, Sigma.ι_map, Category.assoc,
      inputCoproductProjection_self, ← Category.assoc, inputCoproductProjection_self]
    simp only [Category.comp_id, Category.id_comp]
  · rw [← Category.assoc, Sigma.ι_map, Category.assoc,
      inputCoproductProjection_ne _ hij, ← Category.assoc,
      inputCoproductProjection_ne _ hij]
    simp only [comp_zero, zero_comp]

/-- Arbitrary module pullback preserves the original finite coproduct projection. -/
theorem inputCoproductProjection_pullback {I : Type u} [Finite I]
    (A : I → X.Modules) {T : Scheme.{u}} (g : T ⟶ X) (j : I) :
    (PreservesCoproduct.iso (Scheme.Modules.pullback g) A).hom ≫
        inputCoproductProjection (fun i => (Scheme.Modules.pullback g).obj (A i)) j =
      (Scheme.Modules.pullback g).map (inputCoproductProjection A j) := by
  classical
  let F := Scheme.Modules.pullback g
  have inclusion (i : I) :
      F.map (Sigma.ι A i) ≫ (PreservesCoproduct.iso F A).hom =
        Sigma.ι (fun k => F.obj (A k)) i := by
    calc
      _ = (Sigma.ι (fun k => F.obj (A k)) i ≫
          (PreservesCoproduct.iso F A).inv) ≫
            (PreservesCoproduct.iso F A).hom := by
        rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
      _ = _ := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_epi (PreservesCoproduct.iso F A).inv).mp
  apply Sigma.hom_ext
  intro i
  simp only [← Category.assoc, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  rw [inclusion i, ← F.map_comp]
  by_cases hij : i = j
  · subst i
    rw [inputCoproductProjection_self, inputCoproductProjection_self, F.map_id]
  · rw [inputCoproductProjection_ne _ hij, inputCoproductProjection_ne _ hij, F.map_zero]

/-- The point equivalence reads each original argument using its pulled-back projection. -/
theorem polynomialInputPointEquiv_apply (E : S → X.Modules) (Γ : List S)
    {T : Scheme.{u}} (g : T ⟶ X)
    (x : ModulePoint (polynomialInputModule E Γ) g) {s : S} (v : Var Γ s) :
    (polynomialInputPointEquiv E Γ g x).get v =
      x ≫ (Scheme.Modules.pullback g).map
        (inputCoproductProjection (fun p : (Σ s, Var Γ s) => E p.1) ⟨s, v⟩) := by
  change x ≫ (polynomialInputPullbackProductIso E Γ g).hom ≫ Pi.π _ ⟨s, v⟩ = _
  dsimp only [polynomialInputPullbackProductIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc]
  exact congrArg (fun k => x ≫ k)
    (inputCoproductProjection_pullback (fun p : (Σ s, Var Γ s) => E p.1) g ⟨s, v⟩)

/-- The actual input module map applies each carrier map at each typed position. -/
def polynomialInputModuleMap {E F : S → X.Modules}
    (h : ∀ s, E s ⟶ F s) (Γ : List S) :
    polynomialInputModule E Γ ⟶ polynomialInputModule F Γ :=
  Limits.Sigma.map (fun p : (Σ s, Var Γ s) => h p.1)

/-- Identity carrier maps induce the identity map of the actual input module. -/
@[simp] theorem polynomialInputModuleMap_id (E : S → X.Modules) (Γ : List S) :
    polynomialInputModuleMap (fun s => 𝟙 (E s)) Γ = 𝟙 (polynomialInputModule E Γ) :=
  Limits.Sigma.map_id

/-- Composition of arbitrary carrier maps induces composition of actual input maps. -/
theorem polynomialInputModuleMap_comp {E F G : S → X.Modules}
    (h : ∀ s, E s ⟶ F s) (k : ∀ s, F s ⟶ G s) (Γ : List S) :
    polynomialInputModuleMap (fun s => h s ≫ k s) Γ =
      polynomialInputModuleMap h Γ ≫ polynomialInputModuleMap k Γ :=
  (Limits.Sigma.map_comp_map
    (fun v : (Σ s, Var Γ s) => h v.1)
    (fun v : (Σ s, Var Γ s) => k v.1)).symm

/-- The original typed readout applies every arbitrary carrier map componentwise. -/
theorem polynomialInputPointEquiv_map {E F : S → X.Modules}
    (h : ∀ s, E s ⟶ F s) (Γ : List S) {T : Scheme.{u}} (g : T ⟶ X)
    (x : ModulePoint (polynomialInputModule E Γ) g) :
    polynomialInputPointEquiv F Γ g
        (x ≫ (Scheme.Modules.pullback g).map (polynomialInputModuleMap h Γ)) =
      (⟨fun {s} v => (polynomialInputPointEquiv E Γ g x).get v ≫
        (Scheme.Modules.pullback g).map (h s)⟩ :
          Assignment (fun s => ModulePoint (F s) g) Γ) := by
  apply Assignment.ext
  intro s v
  simp only [polynomialInputPointEquiv_apply, Category.assoc, ← Functor.map_comp]
  exact congrArg (fun k => x ≫ (Scheme.Modules.pullback g).map k)
    (inputCoproductProjection_map (fun p : (Σ s, Var Γ s) => h p.1) ⟨s, v⟩)

/-- The actual typed readout commutes with every morphism of test schemes. -/
theorem polynomialInputPointEquiv_pullback (E : S → X.Modules) (Γ : List S)
    {T T' : Scheme.{u}} (g : T ⟶ X) (f : T' ⟶ T)
    (x : ModulePoint (polynomialInputModule E Γ) g) :
    polynomialInputPointEquiv E Γ (f ≫ g)
        (modulePointPullback g f (polynomialInputModule E Γ) x) =
      (⟨fun {s} v => modulePointPullback g f (E s)
        ((polynomialInputPointEquiv E Γ g x).get v)⟩ :
          Assignment (fun s => ModulePoint (E s) (f ≫ g)) Γ) := by
  apply Assignment.ext
  intro s v
  change (polynomialInputPointEquiv E Γ (f ≫ g)
      (modulePointPullback g f (polynomialInputModule E Γ) x)).get v =
    modulePointPullback g f (E s) ((polynomialInputPointEquiv E Γ g x).get v)
  rw [polynomialInputPointEquiv_apply, polynomialInputPointEquiv_apply]
  dsimp only [modulePointPullback]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg
    (fun k => (RealizationFamilies.unitModulePullbackIso f).inv ≫
      (Scheme.Modules.pullback f).map x ≫ k)
    ((Scheme.Modules.pullbackComp f g).hom.naturality
      (inputCoproductProjection (fun p : (Σ s, Var Γ s) => E p.1) ⟨s, v⟩)).symm

/-- Encoding a typed assignment commutes with every test-scheme pullback. -/
theorem polynomialInputPointEquiv_symm_pullback (E : S → X.Modules) (Γ : List S)
    {T T' : Scheme.{u}} (g : T ⟶ X) (f : T' ⟶ T)
    (a : Assignment (fun s => ModulePoint (E s) g) Γ) :
    modulePointPullback g f (polynomialInputModule E Γ)
        ((polynomialInputPointEquiv E Γ g).symm a) =
      (polynomialInputPointEquiv E Γ (f ≫ g)).symm
        (⟨fun {s} v => modulePointPullback g f (E s) (a.get v)⟩ :
          Assignment (fun s => ModulePoint (E s) (f ≫ g)) Γ) := by
  apply (polynomialInputPointEquiv E Γ (f ≫ g)).injective
  rw [polynomialInputPointEquiv_pullback, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end SHIGURE.PolynomialRealizations
