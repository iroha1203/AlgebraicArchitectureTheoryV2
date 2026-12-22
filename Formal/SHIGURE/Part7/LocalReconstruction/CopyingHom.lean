import Formal.SHIGURE.Part7.LocalReconstruction.SheafGraphs
import Formal.SHIGURE.Part2.CopyingCoalgebra
import Formal.SHIGURE.Part2.Recovery.ConstantMaps
import Formal.SHIGURE.Part2.Recovery.RelativeSchemeMaps
import Mathlib.CategoryTheory.HomCongr

/-! # Every morphism of a split copying carrier (Theorem 22.2a, equation 22.3)

## Implementation notes

Each split carrier is represented by the constant scheme of Chapter 4.
We use the relative Yoneda correspondence on every test scheme. Its value on
a test section is the label of the actual image point. Thus the coefficient
rows of Theorem 4.3 classify the complete sheaf morphisms and their finite
graph tables. The support may vary with the input, with no finite bound on
the entire set of input or output labels.
-/

namespace SHIGURE.Reconstruction.CopyingRows

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying

universe u

noncomputable section

section Schemes

variable (S : Scheme.{u}) (X Y : Type u)

/-- The actual sheaf Hom on split carriers is the relative Hom on the two
constant schemes, with no condition on the state labels. -/
def represented :
    (constantSchemeOver S X ⟶ constantSchemeOver S Y) ≃
      (constantCarrier S X ⟶ constantCarrier S Y) :=
  (relativePointsHomEquiv _ _).trans
    (Iso.homCongr (constantCarrierIso S X) (constantCarrierIso S Y))

variable {S X Y} {Z : Type u}

/-- The represented map acts by composition on relative points. -/
theorem represented_eq (f : constantSchemeOver S X ⟶ constantSchemeOver S Y) :
    represented S X Y f =
    (constantCarrierIso S X).inv ≫ relativePointsMap f ≫ (constantCarrierIso S Y).hom := rfl

/-- The identity does not change any label. -/
theorem represented_id : represented S X X (𝟙 _) = 𝟙 _ := by
  rw [represented_eq, relativePointsMap_id, Category.id_comp, Iso.inv_hom_id]

/-- The relative correspondence respects composition of two arbitrary maps. -/
theorem represented_comp (f : constantSchemeOver S X ⟶ constantSchemeOver S Y)
    (g : constantSchemeOver S Y ⟶ constantSchemeOver S Z) :
    represented S X Z (f ≫ g) = represented S X Y f ≫ represented S Y Z g := by
  simp only [represented_eq, relativePointsMap_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- Evaluating a section in the constant scheme recovers its state label at each point. -/
theorem point_label (T : Over S) (a : LocallyConstant T.left X) (p : T.left) :
    let s := (constantCarrierIso S X).inv.val.app (op T) a
    let j := relativePointsEquiv S T (constantSchemeOver S X) s
    j.left p = stateInclusion S X (a p) (T.hom p) := by
  intro s j
  have hj : constantPointLabelsEquiv T X j = a := by
    exact congrArg (fun g : constantCarrier S X ⟶ constantCarrier S X => g.val.app (op T) a)
      (constantCarrierIso S X).inv_hom_id
  have hv : stateLabel (j.left p) = a p := DFunLike.congr_fun hj p
  have hw : (constantSchemeOver S X).hom (j.left p) = T.hom p :=
    congrArg (fun g : T.left ⟶ S => g p) (Over.w j)
  rw [← hv, ← hw]
  exact (stateInclusion_label_over (j.left p)).symm

/-- Read a locally constant section at the specified point of its test. -/
def atPoint (p : S) (a : LocallyConstant S Y) : Y := a p

/-- Sectionwise formula for an arbitrary represented sheaf morphism. -/
theorem represented_app (f : constantSchemeOver S X ⟶ constantSchemeOver S Y)
    (T : Over S) (a : LocallyConstant T.left X) (p : T.left) :
    atPoint p ((represented S X Y f).val.app (op T) a) =
      stateLabel (f.left (stateInclusion S X (a p) (T.hom p))) := by
  let s := (constantCarrierIso S X).inv.val.app (op T) a
  let j := relativePointsEquiv S T (constantSchemeOver S X) s
  change constantPointLabelsEquiv T Y (relativePointsEquiv S T (constantSchemeOver S Y)
    ((relativePointsMap f).val.app (op T) s)) p = _
  rw [relativePointsMap_app]
  change stateLabel (f.left (j.left p)) = _
  exact congrArg (fun q => stateLabel (f.left q)) (point_label T a p)

/-- Ordinary functions are represented by the maps of constant schemes on their labels. -/
theorem represented_states (f : X → Y) :
    represented S X Y (mapStateSchemes S f) = constantCarrierMap S f := by
  ext T x
  apply LocallyConstant.ext
  intro p
  exact (represented_app (mapStateSchemes S f) T.unop x p).trans
    ((stateLabel_mapStateSchemes f _).trans (congrArg f (stateLabel_inclusion _ _)))

end Schemes

variable (R : Type u) [CommRing R] (X Y : Type u)

/-- The split sheaf over an affine coefficient ring. -/
abbrev Split := constantCarrier (Spec (CommRingCat.of R)) X

/-- Theorem 22.2a. Every natural finite graph is read by exactly one family of
finite-support rows satisfying the three equations (22.3). -/
def rows : SheafGraph (Split R X) (Split R Y) ≃ CopyRows R X Y :=
  (SheafGraph.equiv _ _).symm.trans
    ((represented _ X Y).symm.trans (schemeRowsEquiv X Y))

/-- Each copying coalgebra morphism constructs the corresponding natural graph. -/
def coalgebra :
    (CopyCoalgebra R X →ₗc[R] CopyCoalgebra R Y) ≃ SheafGraph (Split R X) (Split R Y) :=
  ((copyingHomEquiv X Y).trans (represented _ X Y)).trans (SheafGraph.equiv _ _)

/-- Over connected nonzero coefficients every graph is obtained from a unique state map. -/
def functions [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] :
    (X → Y) ≃ SheafGraph (Split R X) (Split R Y) :=
  letI : PreconnectedSpace (Spec (CommRingCat.of R)) :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  letI : Nonempty (Spec (CommRingCat.of R)) := inferInstanceAs (Nonempty (PrimeSpectrum R))
  constantCarrierMapsEquiv.trans (SheafGraph.equiv _ _)

variable {R X Y} {Z : Type u}

/-- The particular connected-case bijection is the graph of the ordinary map. -/
theorem functions_apply [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] (f : X → Y) :
    functions R X Y f = SheafGraph.read (constantCarrierMap (Spec (CommRingCat.of R)) f) :=
  rfl

/-- Reading the graph of a represented map gives its original scheme rows. -/
theorem rows_represented (f : CopyScheme R X ⟶ CopyScheme R Y) :
    rows R X Y (SheafGraph.read (represented _ _ _ f)) = schemeRowsEquiv X Y f := by
  change (schemeRowsEquiv X Y) ((represented _ X Y).symm
    (SheafGraph.assemble (SheafGraph.read (represented _ _ _ f)))) = _
  rw [SheafGraph.assemble_read, Equiv.symm_apply_apply]

/-- The three equations (22.3) on the individual entries of a sheaf graph. -/
theorem equations (d : SheafGraph (Split R X) (Split R Y)) (x : X) :
    let a := (rows R X Y d).val x
    a.sum (fun _ r => r) = 1 ∧ (∀ y, a y * a y = a y) ∧ (∀ y z, y ≠ z → a y * a z = 0) :=
  let h := (rows R X Y d).property x
  ⟨h.2.2, h.1, fun _ _ e => h.2.1 e⟩

/-- At a prime, the output of the graph is the unique label selected by the
corresponding clopen part of its row. This formula also describes the inverse. -/
theorem output_iff (d : SheafGraph (Split R X) (Split R Y))
    (T : Over (Spec (CommRingCat.of R))) (a : LocallyConstant T.left X) (p : T.left) (y : Y) :
    atPoint p (SheafGraph.value d (op T) a) = y ↔
      T.hom p ∈ PrimeSpectrum.basicOpen ((rows R X Y d).val (a p) y) := by
  obtain ⟨f, rfl⟩ := ((represented (Spec (CommRingCat.of R)) X Y).trans
    (SheafGraph.equiv _ _)).surjective d
  change atPoint p (SheafGraph.value (SheafGraph.read (represented _ _ _ f)) (op T) a) = y ↔
    T.hom p ∈ PrimeSpectrum.basicOpen
      ((rows R X Y (SheafGraph.read (represented _ _ _ f))).val (a p) y)
  rw [SheafGraph.value_read, represented_app, rows_represented]
  exact (mem_basicOpen_schemeRows f (a p) y (T.hom p)).symm

/-- Reading the coalgebra action recovers the coefficients on every basis element. -/
theorem rows_coalgebra (f : CopyCoalgebra R X →ₗc[R] CopyCoalgebra R Y) :
    rows R X Y (coalgebra R X Y f) = coalgebraRowsEquiv X Y f :=
  (rows_represented _).trans (schemeRowsEquiv_copyingHomEquiv f)

/-- Graph composition uses the actual composite of copying coalgebra maps. -/
theorem coalgebra_comp (f : CopyCoalgebra R X →ₗc[R] CopyCoalgebra R Y)
    (g : CopyCoalgebra R Y →ₗc[R] CopyCoalgebra R Z) :
    coalgebra R X Z (g.comp f) =
      SheafGraph.comp (coalgebra R X Y f) (coalgebra R Y Z g) := by
  change SheafGraph.read (represented _ _ _ (copyingHomEquiv _ _ (g.comp f))) = _
  rw [copyingHomEquiv_comp, represented_comp, SheafGraph.read_comp]
  rfl

/-- Equation (22.3) with composition. Every sum is finite by the support of its first row. -/
theorem rows_comp (d : SheafGraph (Split R X) (Split R Y))
    (e : SheafGraph (Split R Y) (Split R Z)) (x : X) (z : Z) :
    (rows R X Z (SheafGraph.comp d e)).val x z =
      ((rows R X Y d).val x).sum (fun y r => r * (rows R Y Z e).val y z) := by
  obtain ⟨f, rfl⟩ := (coalgebra R X Y).surjective d
  obtain ⟨g, rfl⟩ := (coalgebra R Y Z).surjective e
  rw [← coalgebra_comp, rows_coalgebra, rows_coalgebra, rows_coalgebra,
    coalgebraRowsEquiv_comp, Finsupp.sum_apply]
  rfl

end

end SHIGURE.Reconstruction.CopyingRows
