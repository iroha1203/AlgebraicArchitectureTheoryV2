import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafSelection

/-! # Selection of written Laws on module sheaves in Theorem 22.2a(1)

## Implementation notes

The two Law families need not have equal index sets. The Chapter 6
restriction matches actual tensor and polynomial expressions. The rank
at a retained sort is read at the original sort, so preserving rank is
independent of the choice of local bases. For pullbacks use the given
natural comparison after assembly to identify the two functors on tables.
-/

noncomputable section
universe u v

namespace SHIGURE.Reconstruction.ReadingTransport

open CategoryTheory

/-- Cancel the final assembly in a comparison of changes of coefficients.
The inverse exists because assembly followed by reading cancels on all maps. -/
def viaAssembly {C D L M : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} L] [Category.{v} M] (e : Cat.of C ≅ Cat.of L) (d : Cat.of D ≅ Cat.of M)
    {U : L ⥤ M} {F : C ⥤ D} (a : U ⋙ d.inv.toFunctor ≅ e.inv.toFunctor ⋙ F) :
    U ≅ transport e d F :=
  eqToIso (show U = U ⋙ d.inv.toFunctor ⋙ d.hom.toFunctor by rw [backward]; rfl) ≪≫
    Functor.isoWhiskerRight a d.hom.toFunctor

end SHIGURE.Reconstruction.ReadingTransport

namespace SHIGURE.Reconstruction.ModuleSheaf.TensorTables

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

variable {k : Type u} [CommRing k] {σ τ : Signature.{u}} {i : SignatureNames σ τ}
  {P : AffineLawPresentation k τ} {Q : AffineLawPresentation k σ}
  (r : LawPresentationRestriction i Q P) (n : τ.SortType → ℕ)
  {X Y : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k))

/-- Forget declarations and Law indices along the indicated syntax map. -/
def modelSelect : Models P n b ⥤ Models Q (n ∘ i.onSort) b :=
  ReadingTransport.transport (modelIso P n b) (modelIso Q (n ∘ i.onSort) b)
    (lawDeclarationRestriction r n b)

/-- Reading and assembly recover restriction on the full model categories. -/
theorem modelSelect_squares :
    modelReading P n b ⋙ modelSelect r n b =
      lawDeclarationRestriction r n b ⋙ modelReading Q (n ∘ i.onSort) b ∧
    modelSelect r n b ⋙ modelAssembly Q (n ∘ i.onSort) b =
      modelAssembly P n b ⋙ lawDeclarationRestriction r n b :=
  ⟨ReadingTransport.reading (modelIso P n b) (modelIso Q (n ∘ i.onSort) b) _,
    ReadingTransport.assembly (modelIso P n b) (modelIso Q (n ∘ i.onSort) b) _⟩

/-- Restricting an assembled Law model retains precisely the named operations. -/
theorem modelSelect_obj (A : Models P n b) :
    ((modelAssembly Q (n ∘ i.onSort) b).obj ((modelSelect r n b).obj A)).obj =
      schemeStructureRestriction i ((modelAssembly P n b).obj A).obj :=
  congrArg (fun M => M.obj) (Functor.congr_obj (modelSelect_squares r n b).2 A)

/-- Each arrow of a Law model uses the same map on its retained sheaf. -/
theorem modelSelect_map {A B : Models P n b} (f : A ⟶ B) (s : σ.SortType) :
    HEq (((modelAssembly Q (n ∘ i.onSort) b).map ((modelSelect r n b).map f)).hom.onSort s)
      (((modelAssembly P n b).map f).hom.onSort (i.onSort s)) := by
  change HEq (((modelSelect r n b ⋙ modelAssembly Q (n ∘ i.onSort) b).map f).hom.onSort s) _
  rw [(modelSelect_squares r n b).2]
  rfl

/-- Identify the actual pullback of tables of realizations with transport
of the original coefficient functor, including its action on arrows. -/
def pullbackTransport (P : AffineLawPresentation k τ) (f : Y ⟶ X) :
    modelPullback P n b f ≅
      ReadingTransport.transport (modelIso P n b) (modelIso P n (f ≫ b))
        (schemeRealizationPullback P n b f) :=
  ReadingTransport.viaAssembly (modelIso P n b) (modelIso P n (f ≫ b))
    (U := modelPullback P n b f) (F := schemeRealizationPullback P n b f)
    (modelComparison P n b f)

/-- The square of restriction with arbitrary coefficient pullback, on all
models and all comparisons, retains exactly the selected written Laws. -/
def modelSelectPullback (f : Y ⟶ X) :
    modelSelect r n b ⋙ modelPullback Q (n ∘ i.onSort) b f ≅
      modelPullback P n b f ⋙ modelSelect r n (f ≫ b) :=
  Functor.isoWhiskerLeft (modelSelect r n b) (pullbackTransport (n ∘ i.onSort) b Q f) ≪≫
    ReadingTransport.compare (modelIso P n b) (modelIso Q (n ∘ i.onSort) (f ≫ b))
      (lawDeclarationRestrictionPullbackIso r n b f)
      (ReadingTransport.transport_comp (modelIso P n b) (modelIso Q (n ∘ i.onSort) b)
        (modelIso Q (n ∘ i.onSort) (f ≫ b)) (lawDeclarationRestriction r n b)
        (schemeRealizationPullback Q (n ∘ i.onSort) b f))
      (ReadingTransport.transport_comp (modelIso P n b) (modelIso P n (f ≫ b))
        (modelIso Q (n ∘ i.onSort) (f ≫ b)) (schemeRealizationPullback P n b f)
        (lawDeclarationRestriction r n (f ≫ b))) ≪≫
          Functor.isoWhiskerRight (pullbackTransport n b P f).symm (modelSelect r n (f ≫ b))

end SHIGURE.Reconstruction.ModuleSheaf.TensorTables
