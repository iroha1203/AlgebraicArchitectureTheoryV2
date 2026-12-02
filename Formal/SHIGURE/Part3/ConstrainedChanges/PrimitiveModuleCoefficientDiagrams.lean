import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveModuleCoefficientTransport

/-!
# Scalar extension of the original based diagrams

For every untested linear state, the based comparison is made in the target
module category. Both endpoint identifications use the basis of the extended
module. Naturality and coherence retain the scalar-extension unit and compositor.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PrimitiveModuleRules

open CategoryTheory PrimitiveRecords PrimitiveModuleCoefficients
open PrimitiveCoefficientDiagrams PrimitiveCoefficientReadout PrimitiveCoefficientRules

/-- Forget the two base marks of the actual raw record and retain its original module arrow. -/
abbrev diagram (R : Coeff) := rawDiagram (basedEndpoint R) (basedEndpoint R) (display.app R) (marks R)

/-- The new coordinate state is conjugate to extension of the original untested linear map. -/
private theorem scalarSquare {R S : Coeff} (f : R ⟶ S) (x : Raw (marks R)) :
    (scalarIso f).hom ≫ (moduleFamily.map f.toLoc).toFunctor.map (rawState R x) =
      scalarState S (f.hom (coordinate R x)) ≫ (scalarIso f).hom := by
  rw [← recoverState R x]
  exact (scalarState_square f (coordinate R x)).symm

/-- The raw record after extension is compared to the extended old diagram, entirely over S. -/
def diagramComparison {R S : Coeff} (f : R ⟶ S) (x : Raw (marks R)) :
    (diagram S).obj ((records.map f).obj x) ≅
      (diagramReindex moduleFamily moduleFamily display f).obj ((diagram R).obj x) :=
  Core.isoMk (Comma.isoMk (scalarIso f) (scalarIso f) (by
    change (scalarIso f).hom ≫ (𝟙 _ ≫ (moduleFamily.map f.toLoc).toFunctor.map (rawState R x) ≫ 𝟙 _) =
      scalarState S (f.hom (coordinate R x)) ≫ (scalarIso f).hom
    simp only [Category.id_comp, Category.comp_id]
    exact scalarSquare f x))

/-- The coefficient comparison commutes with every based record comparison before testing the Laws. -/
def diagrams : RawDiagramTransport moduleFamily moduleFamily display records diagram where
  comparison := diagramComparison
  naturality := by
    intro R S f x y g
    apply Core.hom_ext
    apply Comma.hom_ext <;>
      change 𝟙 _ ≫ (scalarIso f).hom =
        (scalarIso f).hom ≫ (moduleFamily.map f.toLoc).toFunctor.map (𝟙 (regular R)) <;>
      simp
  unit R x := by
    apply Core.hom_ext
    apply Comma.hom_ext <;> exact scalarIso_unit R
  composition := by
    intro R S T f g x
    apply Core.hom_ext
    apply Comma.hom_ext <;>
      change (scalarIso (f ≫ g)).hom ≫ (moduleFamily.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (regular R) =
        𝟙 _ ≫ (scalarIso g).hom ≫ (moduleFamily.map g.toLoc).toFunctor.map (scalarIso f).hom <;>
      rw [Category.id_comp] <;> exact scalarIso_comp f g

/-- The module display is the identity and hence is faithful in every coefficient fiber. -/
instance displayFaithful (R : Coeff) : (display.app R).Faithful :=
  inferInstanceAs (𝟭 (ModuleCat.{0} R)).Faithful

/-- The actual comparison of independent lawful rules induced by these raw scalar squares. -/
abbrev changes :=
  coefficientChangeComparison (W := moduleFamily) (C := moduleFamily) (P := law) (p := display)
    (K := fun _ => Cat.of (Discrete Unit)) (L := fun _ => Cat.of (Discrete Unit))
    (s := basedEndpoint) (t := basedEndpoint) (G := shape) (aux := fun _ => aux)
    (J := marks) (O := operations) (pres := permitted) (extra := permitted) (auxGood := auxiliary)
    admitted records objects diagrams lift

/-- The evaluated syntax of this same rule has the scalar-extension comparison on its lawful maps. -/
abbrev generated :=
  coefficientGeneratedChanges (W := moduleFamily) (C := moduleFamily) (P := law) (p := display)
    (K := fun _ => Cat.of (Discrete Unit)) (L := fun _ => Cat.of (Discrete Unit))
    (s := basedEndpoint) (t := basedEndpoint) (G := shape) (aux := fun _ => aux)
    (J := marks) (O := operations) (pres := permitted) (extra := permitted) (auxGood := auxiliary)
    admitted records objects diagrams lift words meanings sound relations

/-- Both ends of the actual lawful square retain the rank-one extension isomorphism. -/
theorem changes_components {R S : Coeff} (f : R ⟶ S) (x : (admitted.semanticFamily records objects).obj ⟨R⟩) :
    ((changes.naturality f).hom.app x).iso.hom.left.hom = (scalarIso f).hom ∧
    ((changes.naturality f).hom.app x).iso.hom.right.hom = (scalarIso f).hom := ⟨rfl, rfl⟩

end SHIGURE.ConstrainedChanges.PrimitiveModuleRules
