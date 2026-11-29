import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualLawAlgebra

/-! # Projection kernels on every original open

The residual image ideal is represented by the kernel of the actual Law
quotient projection on each open. Naturality of this projection transports
these ideals along the original structure-coordinate isomorphisms. No
affineness, finiteness, or injectivity on nonflat tests is required.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualProjectionIdeals
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe u

/-- A commuting square of ordinary ring equivalences transports the exact projection kernel. -/
private theorem kernel_map_equiv {R S A B : Type*} [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] (e : R ≃+* S) (d : A ≃+* B)
    (p : R →+* A) (q : S →+* B) (square : ∀ r, q (e r) = d (p r)) :
    (RingHom.ker p).map e.toRingHom = RingHom.ker q := by
  have hmap : (RingHom.ker p).map e.toRingHom = (RingHom.ker p).comap e.symm.toRingHom :=
    Ideal.map_comap_of_equiv e
  rw [hmap]
  ext s
  simp only [Ideal.mem_comap, RingHom.mem_ker]
  change p (e.symm s) = 0 ↔ q s = 0
  have h : q s = d (p (e.symm s)) := by simpa only [e.apply_symm_apply] using square (e.symm s)
  rw [h]
  constructor
  · intro hp
    rw [hp, map_zero]
  · intro hp
    apply d.injective
    simpa only [map_zero] using hp

/-- An ordinary ring-valued natural transformation transports its kernels along every actual isomorphism. -/
private theorem naturalTransformation_kernel_map {I : Type*} [Category I]
    {C D : I ⥤ CommRingCat.{u}} (p : C ⟶ D) {x y : I} (h : x ≅ y) :
    (RingHom.ker (p.app x).hom).map ((C.mapIso h).hom.hom) = RingHom.ker (p.app y).hom := by
  apply kernel_map_equiv (C.mapIso h).commRingCatIsoToRingEquiv
    (D.mapIso h).commRingCatIsoToRingEquiv (p.app x).hom (p.app y).hom
  intro r
  exact congrArg (fun f => f.hom r) (p.naturality h.hom)

/-- Normalizing identity direct image carries the original transition square to its vertical algebra square. -/
private theorem normalize_vertical_square {C : Type*} [Category C] (G : C ⥤ C)
    (e : G ≅ 𝟭 C) {A B A' B' : C} (p : A ⟶ B) (q : A' ⟶ B')
    (a : A ⟶ G.obj A') (b : B ⟶ G.obj B') (square : p ≫ b = a ≫ G.map q) :
    (a ≫ e.hom.app A') ≫ q = p ≫ (b ≫ e.hom.app B') := by
  have natural : G.map q ≫ e.hom.app B' = e.hom.app A' ≫ q := e.hom.naturality q
  calc
    (a ≫ e.hom.app A') ≫ q = a ≫ (G.map q ≫ e.hom.app B') := by
      rw [Category.assoc, ← natural]
    _ = (p ≫ b) ≫ e.hom.app B' := by rw [← Category.assoc, ← square]
    _ = p ≫ (b ≫ e.hom.app B') := Category.assoc _ _ _

/-- The original all-test projection squares give a natural transformation on each fixed scheme's structure fiber. -/
private def projectionStructureTransformation {F : StackGeometry.SchemePF.{u}}
    (C D : QuasiCoherentAlgebraOnStack F)
    (p : ∀ T : CoGrothendieck F, (C.algebra T).algebraSheaf ⟶ (D.algebra T).algebraSheaf)
    (natural : ∀ {S T : CoGrothendieck F} (f : S ⟶ T),
      p T ≫ D.transition f = C.transition f ≫ (pushforwardAlgebra f.base).map (p S))
    (T : Scheme.{u}) : C.algebraFunctor T ⟶ D.algebraFunctor T where
  app x := p ⟨T,x.unop⟩
  naturality {x y} f := by
    exact normalize_vertical_square (pushforwardAlgebra (𝟙 T)) (pushforwardAlgebraId T)
      (p ⟨T,x.unop⟩) (p ⟨T,y.unop⟩)
      (C.transition ((CoGrothendieck.ι F T).map f.unop))
      (D.transition ((CoGrothendieck.ι F T).map f.unop))
      (natural ((CoGrothendieck.ι F T).map f.unop))

/-- The actual algebra-sheaf section functor retains the original ring on a given open. -/
private def algebraSectionRingFunctor (T : Scheme.{u}) (U : T.Opens) :
    Under T.sheaf ⥤ CommRingCat.{u} :=
  Under.forget _ ⋙ sheafToPresheaf _ _ ⋙ (CategoryTheory.evaluation _ CommRingCat).obj (op U)

/-- The original covariant structure-coordinate isomorphism for an arbitrary actual algebra family. -/
private def structureCoordinateIso {F : StackGeometry.SchemePF.{u}}
    (C : QuasiCoherentAlgebraOnStack F) {T : Scheme.{u}}
    {x y : F.obj (.mk (op T))} (h : x ≅ y) (U : T.Opens) :
    (C.algebra (⟨T,x⟩ : CoGrothendieck F)).algebraSheaf.right.val.obj (op U) ≅
      (C.algebra (⟨T,y⟩ : CoGrothendieck F)).algebraSheaf.right.val.obj (op U) :=
  ((CategoryTheory.evaluation _ CommRingCat).obj (op U)).mapIso
    ((sheafToPresheaf _ _).mapIso ((Under.forget _).mapIso
      ((C.algebraFunctor T).mapIso h.symm.op)))

/-- Naturality on the actual structure fiber transports projection kernels on every original open. -/
private theorem kernel_structureIso {F : StackGeometry.SchemePF.{u}}
    (C D : QuasiCoherentAlgebraOnStack F)
    (p : ∀ T : CoGrothendieck F, (C.algebra T).algebraSheaf ⟶ (D.algebra T).algebraSheaf)
    (natural : ∀ {S T : CoGrothendieck F} (f : S ⟶ T),
      p T ≫ D.transition f = C.transition f ≫ (pushforwardAlgebra f.base).map (p S))
    {T : Scheme.{u}} {x y : F.obj (.mk (op T))} (h : x ≅ y) (U : T.Opens) :
    (RingHom.ker ((p ⟨T,x⟩).right.val.app (op U)).hom).map
        (structureCoordinateIso C h U).hom.hom =
      RingHom.ker ((p ⟨T,y⟩).right.val.app (op U)).hom := by
  exact naturalTransformation_kernel_map
    (Functor.whiskerRight (projectionStructureTransformation C D p natural T)
      (algebraSectionRingFunctor T U)) h.symm.op

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The full residual ideal on an arbitrary open is the kernel of the actual original Law projection. -/
def originalLawImageIdeal (T : CoGrothendieck F) (U : T.base.Opens) :
    Ideal (((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf.right.val.obj (op U)) :=
  RingHom.ker (((ResidualOnStack.originalLawProjection P valid atlas hA T).right.val.app (op U)).hom)

/-- Membership in the actual projection ideal means that the actual quotient section is zero. -/
theorem mem_originalLawImageIdeal_iff (T : CoGrothendieck F) (U : T.base.Opens)
    (a : ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf.right.val.obj (op U)) :
    a ∈ originalLawImageIdeal P valid atlas hA T U ↔
      (ResidualOnStack.originalLawProjection P valid atlas hA T).right.val.app (op U) a = 0 :=
  RingHom.mem_ker

/-- The actual ambient structure-coordinate isomorphism retains precisely the original Main coordinate pipeline. -/
def originalStructureCoordinateIso {T : Scheme.{u}} {x y : F.obj (.mk (op T))}
    (h : x ≅ y) (U : T.Opens) :
    ((P.symmetricAlgebra valid atlas hA).algebra (⟨T,x⟩ : CoGrothendieck F)).algebraSheaf.right.val.obj (op U) ≅
      ((P.symmetricAlgebra valid atlas hA).algebra (⟨T,y⟩ : CoGrothendieck F)).algebraSheaf.right.val.obj (op U) :=
  structureCoordinateIso (P.symmetricAlgebra valid atlas hA) h U

/-- Every original structure isomorphism transports the full projection ideal on every open. -/
theorem originalLawImageIdeal_structureIso {T : Scheme.{u}}
    {x y : F.obj (.mk (op T))} (h : x ≅ y) (U : T.Opens) :
    (originalLawImageIdeal P valid atlas hA (⟨T,x⟩ : CoGrothendieck F) U).map
        (originalStructureCoordinateIso P valid atlas hA h U).hom.hom =
      originalLawImageIdeal P valid atlas hA (⟨T,y⟩ : CoGrothendieck F) U :=
  kernel_structureIso (P.symmetricAlgebra valid atlas hA) (ResidualOnStack.originalLawAlgebra P valid atlas hA)
    (ResidualOnStack.originalLawProjection P valid atlas hA)
    (fun f => ResidualOnStack.originalLawProjection_natural P valid atlas hA f) h U

end SHIGURE.StackQuantities.ResidualProjectionIdeals
