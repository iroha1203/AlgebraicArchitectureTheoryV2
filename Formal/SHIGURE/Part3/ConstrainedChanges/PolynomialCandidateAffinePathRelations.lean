import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAffineEdges

/-! # Actual affine path relations of the original polynomial candidates

The independently realized generator action reads the native point action
on every finite path and reflects the original named equations.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
open AlgebraicGeometry CategoryTheory SchemeDescent Opposite
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The carrier of a theory pullback is indexed by the induced sort map. This identifies
the target carrier used by the point action for an arrow in the theory quotient. -/
private theorem sheaf_pullback_carrier {X : Scheme.{u}} {T U : PolynomialTheory.{u}}
    (f : T ⟶ U) (B : LocallyFreePolynomialModels X U.obj) :
    (((sheafPolynomialDiagramSemantics X).map f.op.toLoc).toFunctor.obj B).str.carrier =
      B.str.carrier ∘ Theory.sortMap f.hom := by
  change ((LocallyFreePolynomialModels.PolynomialTheory.modelPullback f).obj B).str.carrier = _
  exact Quotient.inductionOn
    (motive := fun q : T.obj ⟶ U.obj =>
      ((LocallyFreePolynomialModels.PolynomialTheory.modelPullback (X := X)
        (ObjectProperty.homMk q : T ⟶ U)).obj B).str.carrier =
          B.str.carrier ∘ Theory.sortMap q)
    f.hom (fun _ => rfl)

/-- The points of a total model at the scheme test `g`, with each point labelled by its
theory sort. The sort label records the theory component of a point action. -/
private abbrev SheafPoints {X Y : Scheme.{u}} (g : Y ⟶ X)
    (A : TotalCategory (sheafPolynomialDiagramSemantics X)) :=
  Σ s : A.base.obj.signature.SortType, ModulePoint (A.fiber.str.carrier s) g

/-- Act on a labelled point by the arrow's sort map and the pullback of its carrier map.
The carrier identification for theory pullback types the output at the target sort. -/
private def sheafPointMap {X Y : Scheme.{u}} (g : Y ⟶ X)
    {A B : TotalCategory (sheafPolynomialDiagramSemantics X)} (f : A ⟶ B) :
    SheafPoints g A → SheafPoints g B
  | ⟨s, x⟩ => ⟨Theory.sortMap f.base.hom s,
      cast (congrArg (fun E : X.Modules => ModulePoint E g)
        (congrFun (sheaf_pullback_carrier f.base B.fiber) s))
        (x ≫ (Scheme.Modules.pullback g).map (f.fiber.onSort s))⟩

/-- Identify the state of a total identity using the identity law of theory pullback.
This lets the point action compute that identity on each carrier. -/
private theorem sheaf_total_state_id {X : Scheme.{u}}
    (A : TotalCategory (sheafPolynomialDiagramSemantics X)) :
    (𝟙 A : A ⟶ A).fiber =
      eqToHom ((congrArg
        (fun F : LocallyFreePolynomialModels X A.base.obj ⥤ LocallyFreePolynomialModels X A.base.obj =>
          F.obj A.fiber)
        (LocallyFreePolynomialModels.PolynomialTheory.modelPullback_id A.base)).symm) := by
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]
  simp only [Functor.toPseudoFunctor'_mapId, eqToIso.inv, Cat.eqToHom_app]

/-- Read total composition in a single source theory fiber, using the functorial composition
law for theory pullback. This is the state formula used to compose point actions. -/
private theorem sheaf_total_state_comp {X : Scheme.{u}}
    {A B C : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (f : A ⟶ B) (h : B ⟶ C) :
    (f ≫ h).fiber = f.fiber ≫
      (LocallyFreePolynomialModels.PolynomialTheory.modelPullback f.base).map h.fiber ≫
        eqToHom ((congrArg
          (fun F : LocallyFreePolynomialModels X C.base.obj ⥤ LocallyFreePolynomialModels X A.base.obj =>
            F.obj C.fiber)
          (LocallyFreePolynomialModels.PolynomialTheory.modelPullback_comp f.base h.base)).symm) := by
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
  simp only [Functor.toPseudoFunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app]
  rfl

/-- Compute composition in a fixed model fiber on a carrier. This reads the two state maps
after they have been placed in the same theory fiber. -/
private theorem sheaf_row_comp_onSort {X : Scheme.{u}} (T : PolynomialTheory.{u})
    {A B C : (sheafPolynomialDiagramSemantics X).obj ⟨op T⟩}
    (f : A ⟶ B) (h : B ⟶ C) (s : T.obj.signature.SortType) :
    (@CategoryStruct.comp ((sheafPolynomialDiagramSemantics X).obj ⟨op T⟩)
      ((sheafPolynomialDiagramSemantics X).obj ⟨op T⟩).str.toCategoryStruct
      A B C f h).onSort s = f.onSort s ≫ h.onSort s := rfl

/-- Read transport between equal models as transport of their carrier at each sort. This
accounts for the comparison maps in the total category's identity and composition laws. -/
private theorem sheaf_row_eqToHom_onSort {X : Scheme.{u}} (T : PolynomialTheory.{u})
    {A B : (sheafPolynomialDiagramSemantics X).obj ⟨op T⟩} (same : A = B)
    (s : T.obj.signature.SortType) :
    (@eqToHom ((sheafPolynomialDiagramSemantics X).obj ⟨op T⟩)
      ((sheafPolynomialDiagramSemantics X).obj ⟨op T⟩).str.toCategoryStruct A B same).onSort s =
      eqToHom (congrArg (fun M : (sheafPolynomialDiagramSemantics X).obj ⟨op T⟩ =>
        M.str.carrier s) same) := by
  cases same
  rfl

/-- The identity law for the point functor follows from the identity comparison in the
total category and the identity law of module pullback. -/
private theorem sheafPointMap_id {X Y : Scheme.{u}} (g : Y ⟶ X)
    (A : TotalCategory (sheafPolynomialDiagramSemantics X)) :
    sheafPointMap g (𝟙 A) = id := by
  funext ⟨s, x⟩
  change (⟨s, _⟩ : SheafPoints g A) = ⟨s, x⟩
  apply congrArg (fun x : ModulePoint (A.fiber.str.carrier s) g =>
    (⟨s, x⟩ : SheafPoints g A))
  rw [sheaf_total_state_id, sheaf_row_eqToHom_onSort]
  simp only [eqToHom_refl, cast_eq]
  change x ≫ (Scheme.Modules.pullback g).map (𝟙 (A.fiber.str.carrier s)) = x
  exact (congrArg (fun h : (Scheme.Modules.pullback g).obj (A.fiber.str.carrier s) ⟶
      (Scheme.Modules.pullback g).obj (A.fiber.str.carrier s) => x ≫ h)
    ((Scheme.Modules.pullback g).map_id (A.fiber.str.carrier s))).trans (Category.comp_id x)

/-- The composition law for the point functor combines the sort map of a composite theory
interpretation with composition under module pullback on its carrier. -/
private theorem sheafPointMap_comp {X Y : Scheme.{u}} (g : Y ⟶ X)
    {A B C : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (f : A ⟶ B) (h : B ⟶ C) :
    sheafPointMap g (f ≫ h) = sheafPointMap g h ∘ sheafPointMap g f := by
  rcases A with ⟨T, A⟩
  rcases B with ⟨U, B⟩
  rcases C with ⟨V, C⟩
  rcases f with ⟨⟨a⟩, f⟩
  rcases h with ⟨⟨b⟩, h⟩
  revert f h
  refine Quotient.inductionOn₂ a b ?_
  intro i j f h
  funext ⟨s, x⟩
  simp only [Function.comp_apply, sheafPointMap]
  rw [sheaf_total_state_comp]
  refine Sigma.ext ?_ ?_
  · exact congrFun (Theory.sortMap_comp (Theory.ofInterpretation i) (Theory.ofInterpretation j)) s
  · apply heq_of_eq
    simp only [sheaf_row_comp_onSort, sheaf_row_eqToHom_onSort,
      Functor.map_comp, eqToHom_refl,
      Category.comp_id, Category.assoc, cast_eq]
    rfl

/-- Package the labelled carrier points and their functorial action at a fixed scheme test.
The affine path comparison evaluates the realized path functor through this functor. -/
private def sheafPointFunctor {X Y : Scheme.{u}} (g : Y ⟶ X) :
    TotalCategory (sheafPolynomialDiagramSemantics X) ⥤ Type u where
  obj := SheafPoints g
  map := sheafPointMap g
  map_id := sheafPointMap_id g
  map_comp := sheafPointMap_comp g

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
/-! The original pathFamily is compared after generic carrier coordinates
and generic Type-valued path naturality have eliminated the concrete model.
-/
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
open AlgebraicGeometry CategoryTheory SchemeDescent Opposite
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations
open PolynomialCandidatePointLocal

/-- Read labelled carrier points as coordinate vectors at an affine algebra test. The
given free frames supply the sortwise point equivalences. -/
private def framedCoordinates {R : Type u} [CommRing R] {sig : Signature.{u}}
    (rank : sig.SortType → ℕ) (E : sig.SortType → (Spec (.of R)).Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s)
    (S : Type u) [CommRing S] [Algebra R S] :
    letI : Algebra Γ(Spec (.of R), ⊤) S := Algebra.compHom S
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
    (Σ s, ModulePoint (E s) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S)) ≃
      (Σ s, Fin (rank s) → S) := by
  letI : Algebra Γ(Spec (.of R), ⊤) S := Algebra.compHom S
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
  exact Equiv.sigmaCongrRight (fun s => freeChartCarrierPointEquiv rank E frame S s)

/-- Read a bounded mixed edge on points using the two given free frames. The hypothesis
`reading` identifies its carrier maps with the natural linear family via the affine
free-chart equivalence. -/
private theorem framedRepresentative_points {R : Type u} [CommRing R]
    {T U : PolynomialTheory.{u}} {m : T.obj.signature.SortType → ℕ}
    {n : U.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds T.obj.signature} {e : SheafPolynomialDegreeBounds U.obj.signature}
    (A : SheafPolynomialModel (Spec (.of R)) T.obj m d)
    (B : SheafPolynomialModel (Spec (.of R)) U.obj n e)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s)
    (b : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n s) ≅ B.str.carrier s)
    (i : Interpretation T.obj U.obj) (H : SheafPolynomialChange i A B)
    (N : NaturalLinearStateFamily R i.onSort m n)
    (reading : specFreeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier a b i.onSort H.onSort = N)
    (S : Type u) [CommRing S] [Algebra R S] :
    letI : Algebra Γ(Spec (.of R), ⊤) S := Algebra.compHom S
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
    ∀ y : SheafPoints (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S)
        (⟨T, LocallyFreePolynomialModels.ofBounded A⟩ : TotalCategory (sheafPolynomialDiagramSemantics (Spec (.of R)))),
      framedCoordinates n B.str.carrier b S
        (sheafPointMap (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S)
          (boundedSheafPolynomialPrimitiveEdge (S := T) (T := U) i A B H) y) =
      (fun z : Σ s, Fin (m s) → S => (⟨i.onSort z.1, N.app S z.1 z.2⟩ : Σ s, Fin (n s) → S))
        (framedCoordinates m A.str.carrier a S y) := by
  letI : Algebra Γ(Spec (.of R), ⊤) S := Algebra.compHom S
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
  intro ⟨s, y⟩
  change (⟨i.onSort s, freeChartCarrierPointEquiv n B.str.carrier b S (i.onSort s)
      (y ≫ (Scheme.Modules.pullback
        (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S)).map (H.onSort s))⟩ :
        Σ s, Fin (n s) → S) =
    ⟨i.onSort s, N.app S s (freeChartCarrierPointEquiv m A.str.carrier a S s y)⟩
  apply congrArg (fun z => (⟨i.onSort s, z⟩ : Σ s, Fin (n s) → S))
  have h := specFreeChartCarrierNaturalsEquiv_point m n A.str.carrier B.str.carrier a b i.onSort H.onSort S s y
  rw [reading] at h
  exact h.symm

/-- Extend a coordinate comparison from generators to all finite paths. The supplied
identity and append laws are the induction rules for the raw coordinate action. -/
private theorem pathCoordinates_readout {V : Type u} [Quiver V]
    (F : Paths V ⥤ Type u) (state : V → Type u) (coordinates : ∀ v, F.obj v → state v)
    (edge : ∀ {a b : V}, (a ⟶ b) → state a → state b)
    (raw : ∀ {a b : V}, Quiver.Path a b → state a → state b)
    (unit : ∀ a, raw (Quiver.Path.nil : Quiver.Path a a) = id)
    (append : ∀ {a b c : V} (p : Quiver.Path a b) (e : b ⟶ c),
      raw (p.cons e) = edge e ∘ raw p)
    (generator : ∀ {a b : V} (e : a ⟶ b) (y : F.obj a),
      coordinates b (F.map e.toPath y) = edge e (coordinates a y))
    {a b : V} (p : Quiver.Path a b) (y : F.obj a) :
    coordinates b (F.map p y) = raw p (coordinates a y) := by
  induction p with
  | nil =>
      rw [show F.map (Quiver.Path.nil : Quiver.Path a a) = 𝟙 _ from F.map_id a, unit]
      rfl
  | @cons b c p e ih =>
      have step := F.map_comp p e.toPath
      change F.map (p.comp e.toPath) = _ at step
      rw [Quiver.Path.comp_toPath_eq_cons] at step
      rw [step]
      change coordinates c (F.map e.toPath (F.map p y)) = _
      rw [generator, append, Function.comp_apply, ih]

/-- Extend a functor's generator comparison to each whole path arrow, using the identity
and append laws for the proposed arrow assignment. -/
private theorem pathHom_readout {V : Type u} [Quiver V] {C : Type*} [Category* C]
    (F : Paths V ⥤ C) (edge : ∀ {a b : V}, (a ⟶ b) → (F.obj a ⟶ F.obj b))
    (raw : ∀ {a b : V}, Quiver.Path a b → (F.obj a ⟶ F.obj b))
    (unit : ∀ a, raw (Quiver.Path.nil : Quiver.Path a a) = 𝟙 (F.obj a))
    (append : ∀ {a b c : V} (p : Quiver.Path a b) (e : b ⟶ c), raw (p.cons e) = raw p ≫ edge e)
    (generator : ∀ {a b : V} (e : a ⟶ b), F.map e.toPath = edge e)
    {a b : V} (p : Quiver.Path a b) : F.map p = raw p := by
  induction p with
  | nil => exact (F.map_id _).trans (unit _).symm
  | @cons b c p e ih =>
      have step := F.map_comp p e.toPath
      change F.map (p.comp e.toPath) = _ at step
      rw [Quiver.Path.comp_toPath_eq_cons] at step
      exact step.trans ((congrArg₂ (fun f g => f ≫ g) ih (generator e)).trans (append p e).symm)

section SpecPathReading
variable {k R : Type u} [CommRing k] [CommRing R]
    (P : PolynomialDiagramSpec k) (D : NaturalDiagramData P R)

/-- Each path is the existing free path action of the same reconstructed
actual sheaf edges, on the same reconstructed vertex models. -/
def realizedPaths : Paths P.shape.Vertex ⥤
    TotalCategory (sheafPolynomialDiagramSemantics (Spec (.of R))) :=
  Paths.lift (realizedEdges P D)

/-- The free path lift evaluates a one-edge path as its bounded sheaf edge in Definition
8.5. This is the arrow used in the generator comparison on affine points. -/
private theorem realizedPaths_generator (e : P.shape.Edge) :
    (realizedPaths P D).map e.2.2.toPath =
      boundedSheafPolynomialPrimitiveEdge
        (S := polynomialCandidateVertexTheory P e.1) (T := polynomialCandidateVertexTheory P e.2.1)
        (P.interpretation e) (Realization.model D e.1) (Realization.model D e.2.1)
        (Realization.edge D e) := Paths.lift_toPath _ _

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Every original affine path acts on actual points of the same models at the
specified coefficient-algebra test. -/
private def specPointDiagram : Paths P.shape.Vertex ⥤ Type u := by
  letI : Algebra Γ(Spec (.of R), ⊤) S := Algebra.compHom S
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
  exact realizedPaths P D ⋙
    sheafPointFunctor (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S)

/-- The original natural H on every labelled coordinate state of one edge. -/
private def rawEdgeValue {a b : P.shape.Vertex} (e : a ⟶ b)
    (z : Σ s, Fin (P.rank a s) → S) : Σ s, Fin (P.rank b s) → S :=
  ⟨(P.interpretation ⟨a, b, e⟩).onSort z.1, (D.edge ⟨a, b, e⟩).val.app S z.1 z.2⟩

/-- Evaluate a labelled coordinate state along a path using the composite interpretation
and the original `pathFamily` at the chosen coefficient algebra. -/
private def rawPathValue {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    (Σ s, Fin (P.rank a s) → S) → (Σ s, Fin (P.rank b s) → S)
  | ⟨s, x⟩ => ⟨(P.pathInterpretation p).onSort s, (D.pathFamily p).app S s x⟩

/-- The empty-path rule for the raw coordinate action comes from the identity cases of
`pathInterpretation` and `pathFamily`. -/
private theorem rawPathValue_nil (a : P.shape.Vertex) :
    rawPathValue P D S (Quiver.Path.nil : Quiver.Path a a) = id := by
  funext ⟨s, x⟩
  rfl

/-- The append rule for the raw coordinate action uses composition of the original natural
linear families at the chosen coefficient algebra. -/
private theorem rawPathValue_cons {a b c : P.shape.Vertex} (p : Quiver.Path a b) (e : b ⟶ c) :
    rawPathValue P D S (p.cons e) =
      rawEdgeValue P D S e ∘ rawPathValue P D S p := by
  funext ⟨s, x⟩
  apply congrArg (fun z => (⟨(P.interpretation ⟨b, c, e⟩).onSort
    ((P.pathInterpretation p).onSort s), z⟩ : Σ s, Fin (P.rank c s) → S))
  exact NaturalLinearStateFamily.comp_app (D.edge ⟨b, c, e⟩).val (D.pathFamily p) S s x

/-- Use the reconstructed vertex's free frame to compare its affine test points with the
original coordinate states at that vertex. -/
private def realizedPointCoordinates (v : P.shape.Vertex) :
    (specPointDiagram P D S).obj v ≃ (Σ s, Fin (P.rank v s) → S) :=
  framedCoordinates (P.rank v) (Realization.model D v).str.carrier (Realization.frame D v) S

/-- The generator comparison is stated on the very point functor and state
action used in the path induction. -/
private theorem realizedGenerator_points {a b : P.shape.Vertex} (e : a ⟶ b) :
    ∀ y : (specPointDiagram P D S).obj a,
      realizedPointCoordinates P D S b ((specPointDiagram P D S).map e.toPath y) =
        rawEdgeValue P D S e (realizedPointCoordinates P D S a y) := by
  dsimp only [specPointDiagram, Functor.comp_obj, Functor.comp_map, sheafPointFunctor, rawEdgeValue]
  rw [realizedPaths_generator P D (⟨a, b, e⟩ : P.shape.Edge)]
  exact framedRepresentative_points
    (T := polynomialCandidateVertexTheory P a) (U := polynomialCandidateVertexTheory P b)
    (Realization.model D a) (Realization.model D b)
    (Realization.frame D a) (Realization.frame D b) (P.interpretation ⟨a, b, e⟩)
    (Realization.edge D ⟨a, b, e⟩) (D.edge ⟨a, b, e⟩).val
    (Realization.edge_family D ⟨a, b, e⟩) S

/-- The same actual sheaf path reads its original pathFamily on every
coefficient algebra and every original labelled state. -/
private theorem realizedPath_points {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    letI : Algebra Γ(Spec (.of R), ⊤) S := Algebra.compHom S
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
    ∀ y : SheafPoints (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S)
        ((realizedPaths P D).obj a),
      realizedPointCoordinates P D S b
        (sheafPointMap (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S)
          ((realizedPaths P D).map p) y) =
        rawPathValue P D S p (realizedPointCoordinates P D S a y) := by
  letI : Algebra Γ(Spec (.of R), ⊤) S := Algebra.compHom S
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
  exact pathCoordinates_readout (V := P.shape.Vertex) (specPointDiagram P D S)
    (fun v => Σ s, Fin (P.rank v s) → S) (fun v => realizedPointCoordinates P D S v)
    (fun {a b} e => rawEdgeValue P D S e)
    (rawPathValue P D S) (rawPathValue_nil P D S) (rawPathValue_cons P D S)
    (fun {a b} e => realizedGenerator_points P D S e) p

/-- The theory component of a realized path is its composite interpretation in Definition
8.5. The path comparison uses the generator interpretations and the forgetful functor. -/
private theorem realizedPath_base {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    ((realizedPaths P D).map p).base =
      (ObjectProperty.homMk (Theory.ofInterpretation (P.pathInterpretation p)) :
        polynomialCandidateVertexTheory P a ⟶ polynomialCandidateVertexTheory P b) := by
  let F := realizedPaths P D ⋙ Pseudofunctor.CoGrothendieck.forget
    (sheafPolynomialDiagramSemantics (Spec (.of R)))
  exact pathHom_readout F
    (fun {_ _} e => ObjectProperty.homMk (Theory.ofInterpretation (P.interpretation ⟨_, _, e⟩)))
    (fun {_ _} p => ObjectProperty.homMk (Theory.ofInterpretation (P.pathInterpretation p)))
    (fun a => congrArg (fun i : Interpretation (P.theory a) (P.theory a) =>
      (ObjectProperty.homMk (Theory.ofInterpretation i) :
        polynomialCandidateVertexTheory P a ⟶ polynomialCandidateVertexTheory P a)) (P.pathInterpretation_nil a))
    (fun {a b c} p e => congrArg (fun i : Interpretation (P.theory a) (P.theory c) =>
      (ObjectProperty.homMk (Theory.ofInterpretation i) :
        polynomialCandidateVertexTheory P a ⟶ polynomialCandidateVertexTheory P c)) (P.pathInterpretation_cons p e))
    (fun {a b} e => by
      change ((realizedPaths P D).map e.toPath).base = _
      rw [realizedPaths_generator P D ⟨a, b, e⟩]
      rfl) p

end SpecPathReading
end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
/-! Reflection of the original point relations on the same actual sheaf paths.
-/
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
open AlgebraicGeometry CategoryTheory SchemeDescent Opposite
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations
open PolynomialCandidatePointLocal

section PointReflection
variable {k R : Type u} [CommRing k] [CommRing R]
    (P : PolynomialDiagramSpec k) (D : NaturalDiagramData P R)

/-- Pair the theory at a vertex of Definition 8.5 with its bounded affine model to compare parallel
maps in the total category. -/
private abbrev framedNativeVertex
    (M : ∀ v, SheafPolynomialModel (Spec (.of R)) (P.theory v) (P.rank v) (P.degree v).toSheaf)
    (v : P.shape.Vertex) : TotalCategory (sheafPolynomialDiagramSemantics (Spec (.of R))) :=
  ⟨polynomialCandidateVertexTheory P v, LocallyFreePolynomialModels.ofBounded (M v)⟩

/-- Fixed theory components and all affine labelled point actions determine
the actual sheaf arrows between these independently framed models. -/
private theorem framed_hom_ext
    (M : ∀ v, SheafPolynomialModel (Spec (.of R)) (P.theory v) (P.rank v) (P.degree v).toSheaf)
    (frame : ∀ v s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅
      (M v).str.carrier s)
    {a b : P.shape.Vertex} {f h : framedNativeVertex P M a ⟶ framedNativeVertex P M b}
    (hb : f.base = h.base)
    (hp : ∀ (S : Type u) [CommRing S] [Algebra R S],
      letI : Algebra Γ(Spec (.of R), ⊤) S := Algebra.compHom S
        (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
      sheafPointMap (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S) f =
        sheafPointMap (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S) h) : f = h := by
  rcases f with ⟨⟨i⟩, f⟩
  rcases h with ⟨⟨j⟩, h⟩
  change (ObjectProperty.homMk i : polynomialCandidateVertexTheory P a ⟶
    polynomialCandidateVertexTheory P b) = ObjectProperty.homMk j at hb
  have ij : i = j := congrArg (fun q => q.hom) hb
  cases ij
  have states : f = h := by
    revert f h hp
    refine Quotient.inductionOn i ?_
    intro i f h hp
    apply LocallyFreePolynomialModels.Hom.ext
    apply (specFreeChartCarrierNaturalsEquiv (P.rank a) (P.rank b)
      (M a).str.carrier (M b).str.carrier
      (frame a) (frame b) i.onSort).injective
    apply NaturalLinearStateFamily.ext
    intro S inst alg s x
    letI : Algebra Γ(Spec (.of R), ⊤) S := Algebra.compHom S
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
    let E := freeChartCarrierPointEquiv (P.rank a) (M a).str.carrier
      (frame a) S s
    obtain ⟨y, hy⟩ := E.surjective x
    have points := congrFun (hp S) (⟨s, y⟩ :
      SheafPoints (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S)
        (framedNativeVertex P M a))
    change (⟨i.onSort s, y ≫ (Scheme.Modules.pullback
        (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S)).map (f.onSort s)⟩ :
      Σ t : (P.signature b).SortType, ModulePoint ((M b).str.carrier t)
        (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S)) =
      ⟨i.onSort s, y ≫ (Scheme.Modules.pullback
        (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S)).map (h.onSort s)⟩ at points
    have maps : y ≫ (Scheme.Modules.pullback
        (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S)).map (f.onSort s) =
      y ≫ (Scheme.Modules.pullback
        (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S)).map (h.onSort s) :=
      eq_of_heq (Sigma.mk.inj points).2
    rw [← hy]
    have read_f := specFreeChartCarrierNaturalsEquiv_point (P.rank a) (P.rank b)
      (M a).str.carrier (M b).str.carrier
      (frame a) (frame b) i.onSort f.onSort S s y
    have read_h := specFreeChartCarrierNaturalsEquiv_point (P.rank a) (P.rank b)
      (M a).str.carrier (M b).str.carrier
      (frame a) (frame b) i.onSort h.onSort S s y
    exact read_f.trans ((congrArg (fun z =>
      freeChartCarrierPointEquiv (P.rank b) (M b).str.carrier
        (frame b) S (i.onSort s) z) maps).trans read_h.symm)
  cases states
  rfl


/-- Detect equality of realized arrows with a common theory component by testing their
points over all coefficient algebras. The vertex frames let the free-chart equivalence
recover the original carrier maps from those tests. -/
private theorem realized_hom_ext {a b : P.shape.Vertex}
    {f h : (realizedPaths P D).obj a ⟶ (realizedPaths P D).obj b}
    (hb : f.base = h.base)
    (hp : ∀ (S : Type u) [CommRing S] [Algebra R S],
      letI : Algebra Γ(Spec (.of R), ⊤) S := Algebra.compHom S
        (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
      sheafPointMap (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S) f =
        sheafPointMap (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S) h) : f = h :=
  framed_hom_ext P (Realization.model D) (Realization.frame D) hb hp

end PointReflection

section OriginalRelations
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (P : PolynomialDiagramSpec k) (D : SemanticDiagram P R)

omit [Algebra k R] in
/-- The typed point equalities give equality of labelled original states. -/
private theorem rawPathValue_relation_of_points (N : NaturalDiagramData P R)
    (r : P.shape.RelationName) (S : Type u) [CommRing S] [Algebra R S]
    (points : ∀ (s : (P.signature (P.shape.source r)).SortType)
      (x : Fin (P.rank (P.shape.source r) s) → S)
      (j : Fin (P.rank (P.shape.target r) ((P.pathInterpretation (P.shape.left r)).onSort s))),
      (N.pathFamily (P.shape.left r)).app S s x j =
        (N.pathFamily (P.shape.right r)).app S s x
          (Fin.cast (congrArg (P.rank (P.shape.target r))
            (congrFun (P.relationTyping r).onSort_eq s)) j)) :
    rawPathValue P N S (P.shape.left r) = rawPathValue P N S (P.shape.right r) := by
  have transport {σ τ : Type u} (m : σ → ℕ) (n : τ → ℕ)
      {f g : σ → τ} (eq : f = g)
      (L : NaturalLinearStateFamily R f m n) (K : NaturalLinearStateFamily R g m n)
      (points : ∀ (s : σ) (x : Fin (m s) → S) (j : Fin (n (f s))),
        L.app S s x j = K.app S s x (Fin.cast (congrArg n (congrFun eq s)) j)) :
      (fun z : Σ s, Fin (m s) → S => (⟨f z.1, L.app S z.1 z.2⟩ : Σ t, Fin (n t) → S)) =
        (fun z : Σ s, Fin (m s) → S => (⟨g z.1, K.app S z.1 z.2⟩ : Σ t, Fin (n t) → S)) := by
    cases eq
    funext ⟨s, x⟩
    apply congrArg (fun y => (⟨f s, y⟩ : Σ t, Fin (n t) → S))
    funext j
    exact points s x j
  exact transport _ _ (P.relationTyping r).onSort_eq _ _ points



/-- Convert a named relation's coordinate conditions into equality on labelled states.
`relationTyping` identifies the sort maps and `D.relations` supplies the coordinate
equalities after that identification. -/
private theorem rawPathValue_relation (r : P.shape.RelationName)
    (S : Type u) [CommRing S] [Algebra R S] :
    rawPathValue P D.toNaturalDiagramData S (P.shape.left r) =
      rawPathValue P D.toNaturalDiagramData S (P.shape.right r) :=
  rawPathValue_relation_of_points P D.toNaturalDiagramData r S (D.relations r S)

/-- Every original named relation holds for the actual reconstructed sheaf
path action, as a consequence of the original typed relation and original
point conditions on all coefficient algebras. -/
theorem realizedPaths_relations :
    P.shape.RespectsRelations (realizedPaths P D.toNaturalDiagramData) := by
  intro r
  apply realized_hom_ext P D.toNaturalDiagramData
  · rw [realizedPath_base, realizedPath_base]
    exact ObjectProperty.hom_ext _ ((Theory.ofInterpretation_eq_iff _ _).2 (P.relationTyping r))
  · intro S inst alg
    letI : Algebra Γ(Spec (.of R), ⊤) S := Algebra.compHom S
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
    funext y
    apply (realizedPointCoordinates P D.toNaturalDiagramData S (P.shape.target r)).injective
    rw [realizedPath_points, realizedPath_points, rawPathValue_relation]

end OriginalRelations
end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations RealizationFamilies

section FramedReadout

variable {k R : Type u} [CommRing k] [CommRing R] (P : PolynomialDiagramSpec k)
    (M : ∀ v, SheafPolynomialModel (Spec (.of R)) (P.theory v) (P.rank v) (P.degree v).toSheaf)
    (H : ∀ e : P.shape.Edge, SheafPolynomialChange (P.interpretation e) (M e.1) (M e.2.1))
    (frame : ∀ v s, Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅ (M v).str.carrier s)
    (D : NaturalDiagramData P R)
    (read : ∀ e,
      specFreeChartCarrierNaturalsEquiv (P.rank e.1) (P.rank e.2.1)
        (M e.1).str.carrier (M e.2.1).str.carrier (frame e.1)
        (frame e.2.1) (P.interpretation e).onSort (H e).onSort = (D.edge e).val)

/-- The actual original affine generator action on independently framed
models, with every mixed generator retained. -/
def framedAffineEdges : P.shape.Vertex ⥤q
    TotalCategory (sheafPolynomialDiagramSemantics (Spec (.of R))) where
  obj v := ⟨polynomialCandidateVertexTheory P v,
    LocallyFreePolynomialModels.ofBounded (T := (polynomialCandidateVertexTheory P v).obj) (M v)⟩
  map {v w} f := boundedSheafPolynomialPrimitiveEdge (X := Spec (.of R))
    (S := polynomialCandidateVertexTheory P v) (T := polynomialCandidateVertexTheory P w)
    (m := P.rank v) (n := P.rank w) (d := (P.degree v).toSheaf) (e := (P.degree w).toSheaf)
    (P.interpretation ⟨v, w, f⟩) (M v) (M w) (H ⟨v, w, f⟩)

/-- For the relations of Definition 8.5, recover the theory component of a lifted path by composing
the specified generator interpretations. -/
private theorem framedAffinePath_base {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    ((Paths.lift (framedAffineEdges P M H)).map p).base =
      (ObjectProperty.homMk (Theory.ofInterpretation (P.pathInterpretation p)) :
        polynomialCandidateVertexTheory P a ⟶ polynomialCandidateVertexTheory P b) := by
  let F := Paths.lift (framedAffineEdges P M H) ⋙ Pseudofunctor.CoGrothendieck.forget
    (sheafPolynomialDiagramSemantics (Spec (.of R)))
  exact pathHom_readout F
    (fun {_ _} e => ObjectProperty.homMk (Theory.ofInterpretation (P.interpretation ⟨_, _, e⟩)))
    (fun {_ _} p => ObjectProperty.homMk (Theory.ofInterpretation (P.pathInterpretation p)))
    (fun a => congrArg (fun i : Interpretation (P.theory a) (P.theory a) =>
      (ObjectProperty.homMk (Theory.ofInterpretation i) :
        polynomialCandidateVertexTheory P a ⟶ polynomialCandidateVertexTheory P a)) (P.pathInterpretation_nil a))
    (fun {a b c} p e => congrArg (fun i : Interpretation (P.theory a) (P.theory c) =>
      (ObjectProperty.homMk (Theory.ofInterpretation i) :
        polynomialCandidateVertexTheory P a ⟶ polynomialCandidateVertexTheory P c)) (P.pathInterpretation_cons p e))
    (fun {_ _} e => by
      change ((Paths.lift (framedAffineEdges P M H)).map e.toPath).base = _
      rw [Paths.lift_toPath]
      rfl) p

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Test the lifted affine paths on an arbitrary base algebra as required for the semantic relations
of Definition 8.5. -/
private def framedAffinePointDiagram : Paths P.shape.Vertex ⥤ Type u := by
  letI : Algebra Γ(Spec (.of R), ⊤) S := Algebra.compHom S
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
  exact Paths.lift (framedAffineEdges P M H) ⋙
    sheafPointFunctor (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ S)

/-- Use the chosen vertex frame to express each algebra point as a sort and a vector of the rank
specified in Definition 8.5. -/
private def framedAffinePointCoordinates (v : P.shape.Vertex) :
    (framedAffinePointDiagram P M H S).obj v ≃ (Σ s, Fin (P.rank v s) → S) :=
  framedCoordinates (P.rank v) (M v).str.carrier (frame v) S

include read in
/-- Given the framed edge readout, identify one generator's action on algebra points for the path
induction in Theorem 8.6. -/
private theorem framedAffineGenerator_points {a b : P.shape.Vertex} (e : a ⟶ b)
    (y : (framedAffinePointDiagram P M H S).obj a) :
    framedAffinePointCoordinates P M H frame S b ((framedAffinePointDiagram P M H S).map e.toPath y) =
      rawEdgeValue P D S e (framedAffinePointCoordinates P M H frame S a y) := by
  dsimp only [framedAffinePointDiagram, Functor.comp_obj, Functor.comp_map, sheafPointFunctor, rawEdgeValue]
  rw [Paths.lift_toPath]
  exact framedRepresentative_points (T := polynomialCandidateVertexTheory P a)
    (U := polynomialCandidateVertexTheory P b) (M a) (M b) (frame a) (frame b)
    (P.interpretation ⟨a, b, e⟩) (H ⟨a, b, e⟩) (D.edge ⟨a, b, e⟩).val (read ⟨a, b, e⟩) S y

include read in
/-- Extend the given generator readouts by path composition to compare the two sides of each
relation in Definition 8.5. -/
private theorem framedAffinePath_points {a b : P.shape.Vertex} (p : Quiver.Path a b)
    (y : (framedAffinePointDiagram P M H S).obj a) :
    framedAffinePointCoordinates P M H frame S b ((framedAffinePointDiagram P M H S).map p y) =
      rawPathValue P D S p (framedAffinePointCoordinates P M H frame S a y) :=
  pathCoordinates_readout (V := P.shape.Vertex) (framedAffinePointDiagram P M H S)
    (fun v => Σ s, Fin (P.rank v s) → S) (fun v => framedAffinePointCoordinates P M H frame S v)
    (fun {_ _} e => rawEdgeValue P D S e)
    (rawPathValue P D S) (rawPathValue_nil P D S) (rawPathValue_cons P D S)
    (fun {_ _} e => framedAffineGenerator_points P M H frame D read S e) p y

omit [CommRing S] in
/-- An equality of labelled vectors gives the coordinate equations with
the specified original rank cast. -/
private theorem labelledVector_entry {σ : Type u} {rank : σ → ℕ}
    {s t : σ} (eq : s = t) {x : Fin (rank s) → S} {y : Fin (rank t) → S}
    (same : (⟨s, x⟩ : Σ v, Fin (rank v) → S) = ⟨t, y⟩)
    (i : Fin (rank s)) : x i = y (Fin.cast (congrArg rank eq) i) := by
  cases eq
  exact congrFun (eq_of_heq (Sigma.mk.inj same).2) i

include read in
/-- A named relation of the actual affine generators gives the same
relation on the original natural path family over every coefficient algebra. -/
theorem framedAffinePath_relation (law : P.shape.RespectsRelations (Paths.lift (framedAffineEdges P M H)))
    (r : P.shape.RelationName) (s : (P.signature (P.shape.source r)).SortType)
    (x : Fin (P.rank (P.shape.source r) s) → S)
    (i : Fin (P.rank (P.shape.target r) ((P.pathInterpretation (P.shape.left r)).onSort s))) :
    (D.pathFamily (P.shape.left r)).app S s x i =
      (D.pathFamily (P.shape.right r)).app S s x
        (Fin.cast (congrArg (P.rank (P.shape.target r)) (congrFun (P.relationTyping r).onSort_eq s)) i) := by
  let F := framedAffinePointDiagram P M H S
  let coordinates := framedAffinePointCoordinates P M H frame S
  obtain ⟨y, hy⟩ := (coordinates (P.shape.source r)).surjective ⟨s, x⟩
  have arrows : F.map (P.shape.left r) = F.map (P.shape.right r) := by
    unfold F framedAffinePointDiagram
    exact congrArg (fun h => (sheafPointFunctor _).map h) (law r)
  have left := framedAffinePath_points P M H frame D read S (P.shape.left r) y
  have right := framedAffinePath_points P M H frame D read S (P.shape.right r) y
  have paths := left.symm.trans
    ((congrArg (fun f => coordinates (P.shape.target r) (f y)) arrows).trans right)
  change rawPathValue P D S (P.shape.left r) (coordinates _ y) =
    rawPathValue P D S (P.shape.right r) (coordinates _ y) at paths
  rw [hy] at paths
  exact labelledVector_entry S (congrFun (P.relationTyping r).onSort_eq s) paths i

include read in
omit [CommRing S] [Algebra R S] in
/-- Every named relation of the original affine action yields its full
matrix equality in the original coefficient ring. Only the independently
supplied natural readout and actual path equality are used. -/
theorem framedAffinePath_matrix_relations
    (law : P.shape.RespectsRelations (Paths.lift (framedAffineEdges P M H)))
    (r : P.shape.RelationName) :
    ∀ s i j, diagramPathMatrix P D.readout.matrices (P.shape.left r) s i j =
      diagramPathMatrix P D.readout.matrices (P.shape.right r) s
        (Fin.cast (congrArg (P.rank (P.shape.target r)) (congrFun (P.relationTyping r).onSort_eq s)) i) j := by
  apply (D.readout.pathRelation_iff r).2
  intro S _ _ s x i
  have edges : D.readout.edge = (fun e => (D.edge e).val) :=
    funext (fun e => D.readout_recovers_edge e)
  rw [edges]
  exact framedAffinePath_relation P M H frame D read S law r s x i

include read in
omit [CommRing S] [Algebra R S] in
/-- Original path matrix residuals suffice for all original named
relations in the actual independently framed sheaf action. -/
theorem framedAffinePaths_relations_of_matrices
    (matrix : ∀ (r : P.shape.RelationName) s i j,
      diagramPathMatrix P D.readout.matrices (P.shape.left r) s i j =
        diagramPathMatrix P D.readout.matrices (P.shape.right r) s
          (Fin.cast (congrArg (P.rank (P.shape.target r))
            (congrFun (P.relationTyping r).onSort_eq s)) i) j) :
    P.shape.RespectsRelations (Paths.lift (framedAffineEdges P M H)) := by
  intro r
  apply framed_hom_ext P M frame
  · rw [framedAffinePath_base, framedAffinePath_base]
    exact ObjectProperty.hom_ext _ ((Theory.ofInterpretation_eq_iff _ _).2 (P.relationTyping r))
  · intro S _ _
    letI : Algebra Γ(Spec (.of R), ⊤) S := Algebra.compHom S
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
    change (framedAffinePointDiagram P M H S).map (P.shape.left r) =
      (framedAffinePointDiagram P M H S).map (P.shape.right r)
    funext y
    apply (framedAffinePointCoordinates P M H frame S (P.shape.target r)).injective
    rw [framedAffinePath_points P M H frame D read S, framedAffinePath_points P M H frame D read S]
    have points := (D.readout.pathRelation_iff r).1 (matrix r) S
    have edges : D.readout.edge = (fun e => (D.edge e).val) :=
      funext (fun e => D.readout_recovers_edge e)
    rw [edges] at points
    exact congrFun (rawPathValue_relation_of_points P D r S points)
      (framedAffinePointCoordinates P M H frame S (P.shape.source r) y)

end FramedReadout
end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
