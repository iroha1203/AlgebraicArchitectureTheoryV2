import Formal.SHIGURE.Part4.DeformationsObstructions.TotalData
import Mathlib.Algebra.Homology.HomologicalBicomplex
import Mathlib.Algebra.Category.Grp.Preadditive

/-! # Comparison with the mathlib bicomplex in both directions

## Implementation notes

Grid stores just the successor maps as additive homomorphisms. This lets
the elimination on diagonals evaluate their entries without transports
from arbitrary pairs of related degrees. Here we restore those degrees
with CochainComplex.of twice, preserving both differentials before the
sign is introduced. The outer complex is indexed by cover degree.
-/

noncomputable section
namespace SHIGURE.Totalization.Grid
open CategoryTheory
universe w
variable (B : Grid.{w})

/-- The internal cochain complex at a fixed cover degree. -/
def column (p : ℕ) : CochainComplex Ab.{w} ℕ :=
  CochainComplex.of (B.X p) (fun q => AddCommGrpCat.ofHom (B.v p q))
    (fun q => AddCommGrpCat.hom_ext (AddMonoidHom.ext (B.vv p q)))

/-- The horizontal differential respects the internal differential. -/
def across (p : ℕ) : B.column p ⟶ B.column (p+1) :=
  CochainComplex.ofHom _ _ _ _ _ _ (fun q => AddCommGrpCat.ofHom (B.h p q))
    (fun q => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => (B.hv p q x).symm))

/-- Keep both directions as a complex of complexes. -/
def toBicomplex : HomologicalComplex₂ Ab.{w} (.up ℕ) (.up ℕ) :=
  CochainComplex.of B.column B.across fun p => HomologicalComplex.Hom.ext
    (funext fun q => AddCommGrpCat.hom_ext (AddMonoidHom.ext (B.hh p q)))

/-- The outer differential is the original horizontal map. -/
theorem horizontal (p q : ℕ) :
    (B.toBicomplex.d p (p+1)).f q = AddCommGrpCat.ofHom (B.h p q) := by
  exact congrArg (fun f : B.column p ⟶ B.column (p+1) => f.f q)
    (CochainComplex.of_d B.column B.across (fun i => HomologicalComplex.Hom.ext
      (funext fun j => AddCommGrpCat.hom_ext (AddMonoidHom.ext (B.hh i j)))) p)

/-- The inner differential has no totalization sign. -/
theorem vertical (p q : ℕ) :
    (B.toBicomplex.X p).d q (q+1) = AddCommGrpCat.ofHom (B.v p q) :=
  CochainComplex.of_d (B.X p) (fun j => AddCommGrpCat.ofHom (B.v p j))
    (fun j => AddCommGrpCat.hom_ext (AddMonoidHom.ext (B.vv p j))) q

variable (K : HomologicalComplex₂ Ab.{w} (.up ℕ) (.up ℕ))

/-- Read both successor maps directly from a mathlib bicomplex. -/
def ofBicomplex : Grid.{w} where
  X p q := (K.X p).X q
  h p q := ((K.d p (p+1)).f q).hom
  v p q := ((K.X p).d q (q+1)).hom
  hh p q x := ConcreteCategory.congr_hom (K.d_f_comp_d_f p (p+1) (p+2) q) x
  vv p q x := ConcreteCategory.congr_hom ((K.X p).d_comp_d q (q+1) (q+2)) x
  hv p q x := ConcreteCategory.congr_hom (K.d_comm p (p+1) q (q+1)).symm x

/-- Extracting the two directions recovers the original grid. -/
theorem of_to : ofBicomplex B.toBicomplex = B := by
  have h : (ofBicomplex B.toBicomplex).h = B.h := by
    funext p q
    exact congrArg AddCommGrpCat.Hom.hom (B.horizontal p q)
  have v : (ofBicomplex B.toBicomplex).v = B.v := by
    funext p q
    exact congrArg AddCommGrpCat.Hom.hom (B.vertical p q)
  have eqn (X : ℕ → ℕ → Ab.{w}) (a b : ∀ p q, X p q →+ X (p+1) q)
      (c d : ∀ p q, X p q →+ X p (q+1)) (e : a = b) (f : c = d)
      (ha va ca hb vb cb) :
      Grid.mk X a c ha va ca = Grid.mk X b d hb vb cb := by
    subst b d
    rfl
  exact eqn B.X _ _ _ _ h v _ _ _ _ _ _
/-- The reverse composite is the identity on each bidegree. -/
def toOfIso : (ofBicomplex K).toBicomplex ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun p =>
    HomologicalComplex.Hom.isoOfComponents (fun q => Iso.refl _) (by
      intro q j h
      change q + 1 = j at h
      subst j
      rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id,vertical]
      rfl)) (by
    intro p j h
    change p + 1 = j at h
    subst j
    apply HomologicalComplex.Hom.ext
    funext q
    rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f,
      HomologicalComplex.Hom.isoOfComponents_hom_f _ _,
      HomologicalComplex.Hom.isoOfComponents_hom_f _ _,
      Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id,horizontal]
    rfl)

end SHIGURE.Totalization.Grid
