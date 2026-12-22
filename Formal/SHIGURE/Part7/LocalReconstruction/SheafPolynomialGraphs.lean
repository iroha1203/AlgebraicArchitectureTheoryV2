import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialDegrees
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialNaturalPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialCoordinates

/-! # Polynomial graph tables on module sheaves

## Implementation notes

In the sheaf version of Theorem 22.2a(3) we use all test schemes
as in Part 3. The table index retains the test scheme and its structure
morphism. The outputs of singleton tables satisfy ordinary naturality
without any chosen coefficients or frames. We impose degree by the high-coefficient tests of the free formula
on every affine frame. This is a proposition about the whole family.
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations SchemeDescent

noncomputable section

variable {X Y Z : Scheme.{u}}

/-- The index retains each test scheme and its map to the original base. -/
abbrev Test (X : Scheme.{u}) := Σ T : Scheme.{u}, T ⟶ X

/-- All finite parts of a module-point graph, natural under pullback of tests. -/
structure Graph (E F : X.Modules) where
  /-- An observation specifies a test and the proposed pair of input and output. -/
  table : MapTable (fun a : Test X => ModulePoint E a.2) (fun a => ModulePoint F a.2)
  /-- The graph output travels along every morphism of test schemes. -/
  naturality {T U : Scheme.{u}} (g : T ⟶ X) (f : U ⟶ T) (x : ModulePoint E g) :
    modulePointPullback g f F (table.apply ⟨T, g⟩ x) =
      table.apply ⟨U, f ≫ g⟩ (modulePointPullback g f E x)

namespace Graph

variable {E F H : X.Modules}

/-- The original module point read from a singleton table. -/
def app (G : Graph E F) (T : Scheme.{u}) (g : T ⟶ X) :
    ModulePoint E g → ModulePoint F g := G.table.apply ⟨T, g⟩

/-- The singleton membership test is precisely equality with the recovered value. -/
theorem graph_iff (G : Graph E F) {T : Scheme.{u}} (g : T ⟶ X)
    (x : ModulePoint E g) (y : ModulePoint F g) :
    G.table.graph ⟨T, g⟩ x y ↔ G.app T g x = y :=
  G.table.graph_iff _ _ _

/-- Equal outputs on all tests determine every finite table. -/
@[ext] theorem ext {G K : Graph E F}
    (h : ∀ (T : Scheme.{u}) (g : T ⟶ X) (x : ModulePoint E g), G.app T g x = K.app T g x) :
    G = K := by
  have e : G.table = K.table := MapTable.ext fun a => h a.1 a.2
  cases G
  cases K
  cases e
  rfl

/-- Assemble the actual all-scheme operation used in the Part 3 semantics. -/
def natural (G : Graph E F) : SheafNaturalMap E F where
  app := G.app
  naturality := G.naturality

/-- Read every positive and negative finite observation of an independent operation. -/
def read (η : SheafNaturalMap E F) : Graph E F where
  table := MapTable.read fun a => η.app a.1 a.2
  naturality g f x := by
    rw [MapTable.apply_read, MapTable.apply_read]
    exact η.naturality g f x

/-- Simp evaluates a read graph by the given operation on module points. -/
@[simp] theorem app_read (η : SheafNaturalMap E F) (T : Scheme.{u})
    (g : T ⟶ X) (x : ModulePoint E g) : (read η).app T g x = η.app T g x := by
  simp only [read, app, MapTable.apply_read]

/-- Simp cancels assembly after reading and leaves the full family of test functions. -/
@[simp] theorem natural_read (η : SheafNaturalMap E F) : (read η).natural = η :=
  SheafNaturalMap.ext (app_read η)

/-- Simp cancels reading after assembly and leaves all finite parts of the graph. -/
@[simp] theorem read_natural (G : Graph E F) : read G.natural = G :=
  ext (app_read G.natural)

/-- Free of any frame choices, the original maps and local observations correspond. -/
def equiv (E F : X.Modules) : SheafNaturalMap E F ≃ Graph E F where
  toFun := read
  invFun := natural
  left_inv := natural_read
  right_inv := read_natural

/-- Relational composition uses the whole intermediate module of test points. -/
def comp (G : Graph E F) (K : Graph F H) : Graph E H where
  table := G.table.comp K.table
  naturality g f x := by
    rw [MapTable.apply_comp, MapTable.apply_comp, K.naturality, G.naturality]

/-- Theorem 22.2a(3). Composition assembles to the original composite operation. -/
theorem natural_comp (G : Graph E F) (K : Graph F H) :
    (G.comp K).natural = G.natural.comp K.natural := by
  apply SheafNaturalMap.ext
  intro T g x
  exact MapTable.apply_comp G.table K.table ⟨T, g⟩ x

/-- Pullback of the graph to a new base scheme. -/
def pullback (G : Graph E F) (f : Y ⟶ X) :
    Graph ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F) :=
  read (G.natural.pullback f)

/-- The pullback formula reads the input on the composite test and then
transports the result along the module comparison in Part 3. -/
theorem pullback_app (G : Graph E F) (f : Y ⟶ X) (T : Scheme.{u}) (g : T ⟶ Y)
    (x : ModulePoint ((Scheme.Modules.pullback f).obj E) g) :
    (G.pullback f).app T g x =
      G.app T (g ≫ f) (x ≫ (Scheme.Modules.pullbackComp g f).hom.app E) ≫
        (Scheme.Modules.pullbackComp g f).inv.app F :=
  app_read _ T g x

/-- Simp moves assembly inside pullback, yielding the pullback of the original operation. -/
@[simp] theorem natural_pullback (G : Graph E F) (f : Y ⟶ X) :
    (G.pullback f).natural = G.natural.pullback f := natural_read _

/-- The local unit comparison is the one of the module pullback. -/
theorem pullback_id_app (G : Graph E F) (T : Scheme.{u}) (g : T ⟶ X)
    (x : ModulePoint ((Scheme.Modules.pullback (𝟙 X)).obj E) g) :
    (G.pullback (𝟙 X)).app T g x ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId X).hom.app F) =
      G.app T g (x ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId X).hom.app E)) := by
  rw [pullback, app_read]
  exact G.natural.pullback_id_app T g x

/-- The local composition comparison is the actual comparison of pulled modules. -/
theorem pullback_comp_app (G : Graph E F) (f : Y ⟶ X) (g : Z ⟶ Y)
    (T : Scheme.{u}) (h : T ⟶ Z)
    (x : ModulePoint ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj E)) h) :
    ((G.pullback f).pullback g).app T h x ≫
        (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).hom.app F) =
      (G.pullback (g ≫ f)).app T h
        (x ≫ (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).hom.app E)) := by
  rw [pullback, app_read, natural_pullback, pullback, app_read]
  exact G.natural.pullback_comp_app f g T h x

section Chart

variable (G : Graph E F) (qcE : IsQuasiCoherentModule E) (qcF : IsQuasiCoherentModule F)
  (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
  (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
  (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1)))

/-- On an affine frame the original graph gives a free chart graph over the section ring. -/
def chart : Polynomial.Graph Γ(X, U.1) ι κ :=
  Polynomial.Graph.read (sheafAffineCoordinateNaturalMap G.natural qcE qcF U bE bF)

/-- A frame is used only to evaluate the chosen free chart, on every coefficient algebra. -/
theorem chart_app (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] (x : ι → S) :
    (G.chart qcE qcF U bE bF).app S x =
      sheafAffineAlgebraPointEquiv F qcF U bF S
        (G.app (Spec (.of S)) (sheafAffineAlgebraTest U S)
          ((sheafAffineAlgebraPointEquiv E qcE U bE S).symm x)) :=
  Polynomial.Graph.app_read _ S x

/-- The free universal tuple reads exactly the generic polynomial on this chart. -/
theorem chart_polynomial :
    (G.chart qcE qcF U bE bF).polynomial =
      sheafAffineGenericPolynomial G.natural qcE qcF U bE bF :=
  G.chart_app qcE qcF U bE bF _ MvPolynomial.X

end Chart

/-- The local degree condition tests vanishing of high coefficients on every free frame. -/
def Bounded (G : Graph E F) (d : ℕ) : Prop :=
  ∀ (qcE : IsQuasiCoherentModule E) (qcF : IsQuasiCoherentModule F)
    (U : X.affineOpens) (ι κ : Type u) [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))),
    (G.chart qcE qcF U bE bF).Bounded d

/-- The chart coefficient tests preserve and reflect the actual Part 3 degree predicate. -/
theorem bounded_iff (G : Graph E F) (d : ℕ) :
    G.Bounded d ↔ HasSheafDegreeLE E F d G.natural := by
  constructor
  · intro h qcE qcF U ι κ _ _ bE bF j
    have test := h qcE qcF U ι κ bE bF
    rw [Polynomial.Graph.bounded_iff, chart_polynomial] at test
    exact test j
  · intro h qcE qcF U ι κ _ _ bE bF
    rw [Polynomial.Graph.bounded_iff, chart_polynomial]
    exact h qcE qcF U ι κ bE bF

/-- Reading all graph observations preserves and reflects the degree bound in Part 3. -/
theorem bounded_read_iff (η : SheafNaturalMap E F) (d : ℕ) :
    (read η).Bounded d ↔ HasSheafDegreeLE E F d η := by
  rw [bounded_iff, natural_read]

/-- The unframed correspondence with bounded all-scheme operations. -/
def boundedEquiv (E F : X.Modules) (d : ℕ) :
    {η : SheafNaturalMap E F // HasSheafDegreeLE E F d η} ≃ {G : Graph E F // G.Bounded d} where
  toFun η := ⟨read η.val, (bounded_read_iff _ _).mpr η.property⟩
  invFun G := ⟨G.val.natural, (bounded_iff _ _).mp G.property⟩
  left_inv η := Subtype.ext (natural_read η.val)
  right_inv G := Subtype.ext (read_natural G.val)

end Graph

end

end SHIGURE.Reconstruction.SheafPolynomial
