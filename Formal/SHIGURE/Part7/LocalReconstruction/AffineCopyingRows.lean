import Formal.SHIGURE.Part7.LocalReconstruction.CopyingHomChange
import Formal.SHIGURE.Part7.LocalReconstruction.AffineTestChange

/-! # Copying coefficients on the algebra tests (Theorem 22.2a, equation 22.3)

## Implementation notes

Full faithfulness on carrier sheaves identifies every natural graph on
the test algebras with one graph on all test schemes. The formula on
clopen pieces and the composition and coefficient formulas therefore
describe graphs whose only supplied data were their finite algebra
tables. We verify that restriction retains the actual output section
of each such table.
-/

namespace SHIGURE.Reconstruction.AffineTests.Split

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying

universe u

noncomputable section

variable (R : Type u) [CommRing R] (X Y : Type u)

/-- Restrict a sheaf of small sets to the affine test spectra. -/
abbrev testSheaves :=
  (spectrum (CommRingCat.of R)).sheafPushforwardContinuous (Type u)
    (topology _) (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))

/-- The split carrier on all test algebras. -/
abbrev carrier := (testSheaves R).obj (CopyingRows.Split R X)

/-- Every natural graph on algebra tests has a unique extension to all test schemes. -/
def graphs : SheafGraph (CopyingRows.Split R X) (CopyingRows.Split R Y) ≃
    SheafGraph (carrier R X) (carrier R Y) :=
  (SheafGraph.equiv _ _).symm.trans
    ((Functor.FullyFaithful.ofFullyFaithful (testSheaves R)).homEquiv.trans (SheafGraph.equiv _ _))

/-- Theorem 22.2a. All natural algebra graphs in split presentations are
given by finite-support rows satisfying (22.3). -/
def rows : SheafGraph (carrier R X) (carrier R Y) ≃ CopyRows R X Y :=
  (graphs R X Y).symm.trans (CopyingRows.rows R X Y)

variable {R X Y} {S : Type u} [CommRing S] {Z : Type u}

/-- The original graph output on the test spectrum is retained. -/
theorem graphs_value (d : SheafGraph (CopyingRows.Split R X) (CopyingRows.Split R Y))
    (U : (Site (CommRingCat.of R))ᵒᵖ) (x : (carrier R X).val.obj U) :
    SheafGraph.value (graphs R X Y d) U x =
      SheafGraph.value d ((spectrum _).op.obj U) x :=
  SheafGraph.value_read ((testSheaves R).map (SheafGraph.assemble d)) U x

/-- The restricted graph has the same row coefficients. -/
theorem rows_graphs (d : SheafGraph (CopyingRows.Split R X) (CopyingRows.Split R Y)) :
    rows R X Y (graphs R X Y d) = CopyingRows.rows R X Y d :=
  congrArg (CopyingRows.rows R X Y) ((graphs R X Y).symm_apply_apply d)

/-- Algebra graph composition retains all the natural outputs. -/
theorem graphs_comp (d : SheafGraph (CopyingRows.Split R X) (CopyingRows.Split R Y))
    (e : SheafGraph (CopyingRows.Split R Y) (CopyingRows.Split R Z)) :
    SheafGraph.comp (graphs R X Y d) (graphs R Y Z e) = graphs R X Z (SheafGraph.comp d e) := by
  apply SheafGraph.ext
  intro U x
  rw [SheafGraph.value_comp, graphs_value, graphs_value, graphs_value, SheafGraph.value_comp]

/-- Composition of arbitrary graphs is the finite-support matrix formula. -/
theorem rows_comp (d : SheafGraph (carrier R X) (carrier R Y))
    (e : SheafGraph (carrier R Y) (carrier R Z)) (x : X) (z : Z) :
    (rows R X Z (SheafGraph.comp d e)).val x z =
      ((rows R X Y d).val x).sum (fun y r => r * (rows R Y Z e).val y z) := by
  obtain ⟨d, rfl⟩ := (graphs R X Y).surjective d
  obtain ⟨e, rfl⟩ := (graphs R Y Z).surjective e
  rw [graphs_comp, rows_graphs, rows_graphs, rows_graphs, CopyingRows.rows_comp]

/-- The output on a test prime is the label of its unique designated clopen piece. -/
theorem output_iff (d : SheafGraph (carrier R X) (carrier R Y)) (U : Site (CommRingCat.of R))
    (a : LocallyConstant ((spectrum _).obj U).left X) (p : ((spectrum _).obj U).left) (y : Y) :
    CopyingRows.atPoint (S := ((spectrum _).obj U).left) p (SheafGraph.value d (op U) a) = y ↔
      ((spectrum _).obj U).hom p ∈ PrimeSpectrum.basicOpen ((rows R X Y d).val (a p) y) := by
  obtain ⟨d, rfl⟩ := (graphs R X Y).surjective d
  rw [graphs_value, rows_graphs]
  exact CopyingRows.output_iff d ((spectrum _).obj U) a p y

/-- With only affine tests, the same connected nonzero condition precisely
characterizes when ordinary set maps give all comparisons uniquely. -/
theorem all_functions_iff (R : Type u) [CommRing R] :
    (∀ X Y : Type u, Function.Bijective (fun f : X → Y =>
      graphs R X Y (SheafGraph.read (constantCarrierMap (Spec (CommRingCat.of R)) f)))) ↔
      Nontrivial R ∧ PreconnectedSpace (PrimeSpectrum R) := by
  refine Iff.trans (forall_congr' fun X => forall_congr' fun Y => ?_) (CopyingRows.all_functions_iff R)
  exact Equiv.comp_bijective _ (graphs R X Y)

/-- Restrict the singleton answers to the retained tests and recover every
finite part from them. Naturality uses the same arrow with the new base map. -/
def pull (g : R →+* S) (d : SheafGraph (carrier R X) (carrier R Y)) :
    SheafGraph (carrier S X) (carrier S Y) :=
  ⟨MapTable.read (fun U => SheafGraph.value d ((base (CommRingCat.ofHom g)).op.obj U)), by
    intro U V i x
    rw [MapTable.apply_read, MapTable.apply_read]
    exact SheafGraph.naturality d ((base (CommRingCat.ofHom g)).op.map i) x⟩

/-- Evaluation after changing the structural map uses the original algebra graph. -/
theorem pull_value (g : R →+* S) (d : SheafGraph (carrier R X) (carrier R Y))
    (U : (Site (CommRingCat.of S))ᵒᵖ) (a : (carrier S X).val.obj U) :
    SheafGraph.value (pull g d) U a =
      SheafGraph.value d ((base (CommRingCat.ofHom g)).op.obj U) a :=
  MapTable.apply_read _ _ _

/-- Changing a structural morphism by an equality leaves the output on that scheme unchanged. -/
theorem value_congr (d : SheafGraph (CopyingRows.Split R X) (CopyingRows.Split R Y))
    {A : Scheme.{u}} {f g : A ⟶ Spec (CommRingCat.of R)} (h : f = g) (a : LocallyConstant A X) :
    SheafGraph.value d (op (Over.mk f)) a = SheafGraph.value d (op (Over.mk g)) a := by
  subst g
  rfl

/-- Restricting to test algebras and changing coefficients give the same graph in both orders. -/
theorem pull_graphs (g : R →+* S)
    (d : SheafGraph (CopyingRows.Split R X) (CopyingRows.Split R Y)) :
    pull g (graphs R X Y d) = graphs S X Y (CopyingRows.pull g d) := by
  apply SheafGraph.ext
  intro U a
  rw [pull_value, graphs_value, graphs_value]
  change _ = SheafGraph.value (CopyingRows.pull g d) (op ((spectrum _).obj U.unop)) a
  rw [CopyingRows.pull_value]
  exact value_congr d (Spec.map_comp (CommRingCat.ofHom g) U.unop.unop.hom) a

/-- On every affine graph the coefficient change applies the ring map entrywise. -/
theorem rows_pull (g : R →+* S) (d : SheafGraph (carrier R X) (carrier R Y)) :
    rows S X Y (pull g d) = mapRows g (rows R X Y d) := by
  obtain ⟨d, rfl⟩ := (graphs R X Y).surjective d
  rw [pull_graphs, rows_graphs, rows_graphs, CopyingRows.rows_pull]

/-- The unit coefficient map preserves arbitrary natural algebra graphs. -/
theorem pull_id (d : SheafGraph (carrier R X) (carrier R Y)) :
    pull (RingHom.id R) d = d := by
  obtain ⟨d, rfl⟩ := (graphs R X Y).surjective d
  rw [pull_graphs, CopyingRows.pull_id]

/-- Restriction in two steps is the restriction associated with the composite ring map. -/
theorem pull_comp {D : Type u} [CommRing D] (g : R →+* S) (h : S →+* D)
    (d : SheafGraph (carrier R X) (carrier R Y)) :
    pull h (pull g d) = pull (h.comp g) d := by
  obtain ⟨d, rfl⟩ := (graphs R X Y).surjective d
  rw [pull_graphs, pull_graphs, pull_graphs, CopyingRows.pull_comp]

end

end SHIGURE.Reconstruction.AffineTests.Split
