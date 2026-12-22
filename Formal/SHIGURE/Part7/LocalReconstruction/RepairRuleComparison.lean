import Formal.SHIGURE.Part7.LocalReconstruction.RelativeSpecifiedInverse
import Formal.SHIGURE.Part7.LocalReconstruction.RepairRuleCategory
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingFunctor

/-! # Theorem 22.5 for the full family of physical repairs

## Implementation notes

Use the two actual categorical pullbacks of Construction 8.8. Since the
source is the initial active model and evaluation is in the singleton,
their witnesses are uniquely recoverable. The groupoid of graph tables
therefore recovers the original family by inverse functors, including
the presentation labels. Evaluation at zero then gives the usual
equivalence to solutions and physical repairs. Only this last step
uses a default label to present a repair when none was specified.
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

namespace Table

/-- Both witnesses of the actual change family are uniquely recoverable, even on objects. -/
theorem includeRecord_fst_fst (A : Family H L S W) :
    includeRecord H L S W A.fst.fst = A := by
  rcases A with ⟨⟨A, ⟨⟨⟩⟩, e⟩, ⟨⟨⟨⟩, h⟩⟩, θ⟩
  have he : e = Iso.refl (basePoint H) := by
    apply Iso.ext
    apply Core.hom_ext
    exact (Active.initialModelIsInitial H).hom_ext _ _
  subst e
  have ht : θ = Iso.refl (Discrete.mk ()) := Iso.ext (Subsingleton.elim _ _)
  subst θ
  rfl

variable (c : W ≃ (∀ i, J i))

/-- The assembled change has the empty active source and the unique evaluation witness. -/
def change (A : Table H L S J) : Family H L S W :=
  includeRecord H L S W (assemble c A)

/-- Each hom of the conditional fiber corresponds to a unique table of primitive graphs. -/
def changeHomEquiv (A B : Table H L S J) : (A ⟶ B) ≃ (change c A ⟶ change c B) :=
  (homEquiv c A B).trans (familyHomEquiv (change c A) (change c B)).symm

/-- Mapping a comparison retains each primitive component on every input. -/
theorem changeHom_apply {A B : Table H L S J} (f : A ⟶ B) (x : V) (b : R.A x) :
    (changeHomEquiv c A B f).fst.fst.hom.raw.app x b = f.graph.apply x b := rfl

/-- The fixed source and evaluation introduce no equations beyond the tested comparisons. -/
theorem comparison_ext {A B : Family H L S W} {f g : A ⟶ B}
    (h : ∀ x b, f.fst.fst.hom.raw.app x b = g.fst.fst.hom.raw.app x b) : f = g := by
  apply family_ext
  apply ObjectProperty.hom_ext _
  exact Comparison.ext h

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate)

/-- Assemble the graph tables into the actual family of conditional changes. -/
def toFamily : Table H L S J ⥤ Family H L S W where
  obj := change c
  map {A B} := changeHomEquiv c A B
  map_id A := comparison_ext (id_apply A)
  map_comp f g := comparison_ext (comp_apply f g)

/-- Explicit inverse of assembly on all comparisons, obtained by reading each graph. -/
def fullyFaithful : (toFamily c H L S).FullyFaithful where
  preimage {A B} := (changeHomEquiv c A B).symm
  map_preimage {A B} := (changeHomEquiv c A B).apply_symm_apply
  preimage_map {A B} := (changeHomEquiv c A B).symm_apply_apply

variable {H L S}

/-- Read the original record of the conditional fiber, using the prescribed chart. -/
def fromFamilyObj (A : Family H L S W) : Table H L S J := read c A.fst.fst

/-- Object recovery includes the original identification and evaluation. -/
theorem change_fromFamilyObj (A : Family H L S W) : change c (fromFamilyObj c A) = A := by
  unfold change fromFamilyObj
  rw [assemble_read, includeRecord_fst_fst]

/-- Reading returns all finite parts of the supplied graph and of its label. -/
theorem fromFamilyObj_change (A : Table H L S J) : fromFamilyObj c (change c A) = A :=
  read_assemble c A

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate)

/-- Read the full conditional fiber with its given endpoints. -/
def fromFamily : Family H L S W ⥤ Table H L S J :=
  ReadingFunctor.reading (fullyFaithful c H L S) (fromFamilyObj c) (change_fromFamilyObj c)

/-- Strict recovery of the conditional family, including every comparison. -/
theorem fromFamily_toFamily : fromFamily c H L S ⋙ toFamily c H L S = 𝟭 _ :=
  ReadingFunctor.reading_assembly (fullyFaithful c H L S) _ (change_fromFamilyObj c)

/-- Strict recovery of the finite tables, including every comparison. -/
theorem toFamily_fromFamily : toFamily c H L S ⋙ fromFamily c H L S = 𝟭 _ :=
  ReadingFunctor.assembly_reading (fullyFaithful c H L S) _ (change_fromFamilyObj c)
    (fromFamilyObj_change c)

/-- Theorem 22.5 for Proposition 11.5a, with the two original pullbacks kept intact. -/
def familyEquivalence : Table H L S J ≌ Family H L S W :=
  CategoryTheory.Equivalence.mk (toFamily c H L S) (fromFamily c H L S)
    (eqToIso (toFamily_fromFamily c H L S).symm) (eqToIso (fromFamily_toFamily c H L S))

/-- The comparison as an isomorphism in `Cat` when the label chart matches universes. -/
def familyIso {W : Type max l o} (c : W ≃ (∀ i, J i)) :
    Cat.of (Family H L S W) ≅ Cat.of (Table H L S J) :=
  ReadingFunctor.iso (fullyFaithful c H L S) _ (change_fromFamilyObj c)
    (fromFamilyObj_change c)

/-- The zero evaluation functor to the action groupoid of (22.7). -/
def toSolution (J : I → Type o) : Table H L S J ⥤ Solution H L S where
  obj A := A.valid.solution
  map {A B} := solutionHomEquiv A B
  map_id A := Translation.ext (Subtype.ext (funext fun x => id_apply A x 0))
  map_comp {A B C} f g := by
    apply Translation.ext
    apply Subtype.ext
    funext x
    exact (comp_apply f g x 0).trans (Hom.translation g x _)

/-- Recover the lift and the vertex isomorphism in the original tower. -/
def toPhysical (J : I → Type o) : Table H L S J ⥤ Repair H L S :=
  toSolution H L S J ⋙ realizeFunctor H L S

/-- Assembling the two pullbacks and then solving uses exactly this zero evaluation. -/
theorem toFamily_solution :
    toFamily c H L S ⋙ forgetWitnesses H L S W ⋙ ActionRule.solve H L S W =
      toSolution H L S J := rfl

/-- The comparison with Proposition 11.5a commutes strictly, on every label and every hom.
The parameter `w` selects a representative for the inverse of the equivalence. We keep it
arbitrary to state that the forward comparison is independent of that choice. -/
theorem toFamily_physical (w : W) :
    toFamily c H L S ⋙ (ActionRule.toRepairs H L S w).functor = toPhysical H L S J := rfl

/-- All physical repairs with all labels are recovered on the nose, before passing to classes. -/
def physicalObjects (J : I → Type o) :
    Table H L S J ≃ Repair H L S × (∀ i, J i) :=
  (solutionEquiv H L S J).trans ((repairEquiv H L S).symm.prodCongr (Tables.equiv J).symm)

/-- The inverse returns the specified label on every physical repair.
The comparison functor itself is independent of this choice. -/
def physicalEquivalence (w : W) : Table H L S J ≌ Repair H L S :=
  let E := (familyEquivalence c H L S).trans (ActionRule.toRepairs H L S w)
  Relative.Specified.equivalence (F := toPhysical H L S J) E.fullyFaithfulFunctor
    (fun a => (physicalObjects H L S J).symm (a, c w))
    (fun a => eqToIso (congrArg Prod.fst ((physicalObjects H L S J).apply_symm_apply (a, c w))))

/-- Read the chosen presentation without passing to an isomorphism class. -/
theorem physical_inverse (w : W) (a : Repair H L S) :
    physicalObjects H L S J ((physicalEquivalence c H L S w).inverse.obj a) = (a, c w) :=
  (physicalObjects H L S J).apply_symm_apply (a, c w)

/-- No labels need be chosen to identify the complete set of reidentifications. -/
def physicalHoms (A B : Table H L S J) :
    (A ⟶ B) ≃ ((toPhysical H L S J).obj A ⟶ (toPhysical H L S J).obj B) :=
  (solutionHomEquiv A B).trans
    ((solutionEquivalence H L S).symm.fullyFaithfulFunctor.homEquiv)

variable {H L S}

/-- The physical arrows have the original vertex representatives at zero. -/
theorem physical_app {A B : Table H L S J} (f : A ⟶ B) (x : V) :
    ((toPhysical H L S J).map f).app x = R.vertical (f.graph.apply x 0) := rfl

/-- Formula for every recovered named operation, including the forbidden references. -/
theorem physical_op (A : Table H L S J) (e : Edge V) :
    ((toPhysical H L S J).obj A).op e = R.base e ≫ R.act (A.ops.apply e 0) := rfl

/-- The inverse map on each hom recovers the function on the entire regular carrier. -/
theorem physical_restore (A B : Table H L S J)
    (g : (toPhysical H L S J).obj A ⟶ (toPhysical H L S J).obj B) (x : V) (b : R.A x) :
    ((physicalHoms H L S A B).symm g).graph.apply x b = b + g.vertex x := by
  obtain ⟨f, rfl⟩ := (physicalHoms H L S A B).surjective g
  rw [Equiv.symm_apply_apply]
  exact Hom.translation f x b

/-- The trivial presentation of Proposition 11.5a. -/
def strictChart : Unit ≃ (Unit → Unit) := Equiv.ofUnique _ _

/-- All solutions with the strict fixed identification, without a redundant label. -/
abbrev Strict (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :=
  Table H L S (fun _ : Unit => Unit)

/-- For the strict fixed identification the reading also gives a bijection on repairs. -/
def strictObjects (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :
    Strict H L S ≃ Repair H L S :=
  (physicalObjects H L S (fun _ : Unit => Unit)).trans (Equiv.prodUnique _ _)

end Table

end

end SHIGURE.Reconstruction.RepairRule
