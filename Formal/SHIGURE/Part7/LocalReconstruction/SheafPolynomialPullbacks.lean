import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialCategory
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily

/-! # Scheme coefficient changes of locally free comparison tables

## Implementation notes

Over a morphism of arbitrary schemes, pull back the original operations
and read their graphs at the new tests. The two reconstruction squares
commute as equalities of functors. The unit and composition maps retain
the underlying module isomorphisms, which need not be equalities. We
compute both directions componentwise for subsequent coherence arguments.
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations

noncomputable section

variable {X Y Z : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {A B C : ModelTable X T}

/-- The actual module component obtained from all the linear section tests. -/
def onSort (H : A ⟶ B) (s : T.signature.SortType) : A.data.carrier s ⟶ B.data.carrier s :=
  (Hom.assemble H).onSort s

/-- The entire local arrow is determined by the original sheaf components. -/
theorem onSort_ext {H K : A ⟶ B} (same : ∀ s, onSort H s = onSort K s) : H = K :=
  assembly_injective (LocallyFreePolynomialModels.Hom.ext (funext same))

/-- Local composition is composition on each module. -/
theorem comp_onSort (H : A ⟶ B) (K : B ⟶ C) (s) :
    onSort (H ≫ K) s = onSort H s ≫ onSort K s := by
  change (Hom.comp H K).assemble.onSort s = _
  rw [Hom.assemble_comp]
  rfl

/-- The local identity has the identity on the whole module. -/
theorem id_onSort (A : ModelTable X T) (s) : onSort (𝟙 A) s = 𝟙 (A.data.carrier s) := by
  change (Hom.identity A).assemble.onSort s = _
  rw [Hom.assemble_identity]
  rfl

/-- Equality transport on a table retains the corresponding carrier transport. -/
theorem eqToHom_onSort (h : A = B) (s) :
    onSort (eqToHom h) s = eqToHom (congrArg (fun G => G.data.carrier s) h) := by
  subst B
  exact id_onSort A s

/-- Pullback of all models and all their local linear comparisons along a scheme map. -/
def pullback (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (f : Y ⟶ X) : ModelTable X T ⥤ ModelTable Y T :=
  assembly X T ⋙ LocallyFreePolynomialModels.pullbackFunctor f ⋙ reading Y T

/-- Theorem 22.2a(3). The reading square for arbitrary change of base. -/
theorem reading_pullback (f : Y ⟶ X) :
    reading X T ⋙ pullback T f = LocallyFreePolynomialModels.pullbackFunctor f ⋙ reading Y T := by
  rw [pullback, ← Functor.assoc, reading_assembly, Functor.id_comp]

/-- The inverse square retains every original operation and noninvertible map. -/
theorem pullback_assembly (f : Y ⟶ X) :
    pullback T f ⋙ assembly Y T = assembly X T ⋙ LocallyFreePolynomialModels.pullbackFunctor f := by
  rw [pullback, Functor.assoc, Functor.assoc, reading_assembly, Functor.comp_id]

/-- All linear components are precisely the pulled module maps. -/
theorem pullback_onSort (f : Y ⟶ X) (H : A ⟶ B) (s) :
    onSort ((pullback T f).map H) s = (Scheme.Modules.pullback f).map (onSort H s) :=
  reading_onSort ((Hom.assemble H).pullback f) s

/-- The point readings agree with the pulled graphs at every test scheme. -/
theorem pullback_points (f : Y ⟶ X) (H : A ⟶ B) (s) :
    (Hom.maps ((pullback T f).map H) s).points = (Hom.maps H s).points.pullback f := by
  have he : Hom.maps ((pullback T f).map H) s =
      Comparison.read ((Scheme.Modules.pullback f).map (onSort H s)) := by
    apply Comparison.ext
    rw [Comparison.assemble_read]
    exact pullback_onSort f H s
  exact (congrArg Comparison.points he).trans ((Hom.maps H s).points_pullback f)

/-- Evaluation of the local pullback recovers the pullback model of Part 3, including all Laws. -/
theorem pullback_test (f : Y ⟶ X) (A : ModelTable X T) (W : Scheme.{u}) (q : W ⟶ Y) :
    ((pullback T f).obj A).evaluate W q = (A.assemble.pullback f).toModel W q := by
  apply ObjectProperty.FullSubcategory.ext
  exact Primitives.evaluate_read (A.assemble.pullback f).str W q

/-- The comparison with evaluation on a composite test is the original Part 1 isomorphism. -/
def pullbackTestIso (f : Y ⟶ X) (A : ModelTable X T) (W : Scheme.{u}) (q : W ⟶ Y) :
    ((pullback T f).obj A).evaluate W q ≅ A.evaluate W (q ≫ f) :=
  eqToIso (pullback_test f A W q) ≪≫ A.assemble.pullbackTestModelIso f W q

/-- The test comparison acts by the canonical module composition map at each sort. -/
theorem pullbackTestIso_apply (f : Y ⟶ X) (A : ModelTable X T)
    (W : Scheme.{u}) (q : W ⟶ Y) (s) (x) :
    (pullbackTestIso f A W q).hom.hom.onSort s x =
      x ≫ (Scheme.Modules.pullbackComp q f).hom.app (A.data.carrier s) := by
  rw [pullbackTestIso, Iso.trans_hom, eqToIso.hom, Model.comp_apply, Model.eqToHom_apply]
  rfl

/-- A table over the identity map carries the original module unit isomorphisms. -/
def pullbackIdIso (A : ModelTable X T) : (pullback T (𝟙 X)).obj A ≅ A :=
  (reading X T).mapIso A.assemble.pullbackIdIso ≪≫ eqToIso (read_assemble A)

/-- Two successive table pullbacks carry the original module composition isomorphisms. -/
def pullbackCompIso (f : Y ⟶ X) (g : Z ⟶ Y) (A : ModelTable X T) :
    (pullback T g).obj ((pullback T f).obj A) ≅ (pullback T (g ≫ f)).obj A :=
  eqToIso (congrArg (fun B : LocallyFreePolynomialModels Y T => read (B.pullback g))
    (assemble_read (A.assemble.pullback f))) ≪≫
    (reading Z T).mapIso (A.assemble.pullbackCompIso f g)

/-- Read the original module map underlying a transported natural comparison. -/
theorem onSort_reading {M N : LocallyFreePolynomialModels X T} (H : M ⟶ N) (s) :
    onSort ((reading X T).map H) s = H.onSort s := reading_onSort H s

/-- The forward unit cell has precisely the module component. -/
theorem pullbackIdIso_hom_onSort (A : ModelTable X T) (s) :
    onSort A.pullbackIdIso.hom s = (Scheme.Modules.pullbackId X).hom.app (A.data.carrier s) := by
  rw [pullbackIdIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, comp_onSort,
    onSort_reading, eqToHom_onSort]
  exact Category.comp_id _

/-- The inverse unit cell has precisely the inverse module component. -/
theorem pullbackIdIso_inv_onSort (A : ModelTable X T) (s) :
    onSort A.pullbackIdIso.inv s = (Scheme.Modules.pullbackId X).inv.app (A.data.carrier s) := by
  rw [pullbackIdIso, Iso.trans_inv, eqToIso.inv, Functor.mapIso_inv, comp_onSort,
    onSort_reading, eqToHom_onSort]
  exact Category.id_comp _

/-- The forward composition cell retains the canonical module map. -/
theorem pullbackCompIso_hom_onSort (f : Y ⟶ X) (g : Z ⟶ Y) (A : ModelTable X T) (s) :
    onSort (A.pullbackCompIso f g).hom s =
      (Scheme.Modules.pullbackComp g f).hom.app (A.data.carrier s) := by
  rw [pullbackCompIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, comp_onSort,
    onSort_reading, eqToHom_onSort]
  exact Category.id_comp _

/-- The inverse composition cell retains the inverse canonical module map. -/
theorem pullbackCompIso_inv_onSort (f : Y ⟶ X) (g : Z ⟶ Y) (A : ModelTable X T) (s) :
    onSort (A.pullbackCompIso f g).inv s =
      (Scheme.Modules.pullbackComp g f).inv.app (A.data.carrier s) := by
  rw [pullbackCompIso, Iso.trans_inv, eqToIso.inv, Functor.mapIso_inv, comp_onSort,
    onSort_reading, eqToHom_onSort]
  exact Category.comp_id _

/-- The coefficient unit comparison is natural in all linear table arrows. -/
def pullbackId (X : Scheme.{u}) : pullback T (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents pullbackIdIso (by
    intro A B H
    apply onSort_ext
    intro s
    rw [comp_onSort, comp_onSort, pullback_onSort, Functor.id_map]
    exact (congrArg (fun a => (Scheme.Modules.pullback (𝟙 X)).map (onSort H s) ≫ a)
      (pullbackIdIso_hom_onSort B s)).trans
        (((Scheme.Modules.pullbackId X).hom.naturality (onSort H s)).trans
          (congrArg (fun a => a ≫ onSort H s) (pullbackIdIso_hom_onSort A s).symm)))

/-- The coefficient composition comparison is natural in all linear table arrows. -/
def pullbackComp (f : Y ⟶ X) (g : Z ⟶ Y) :
    pullback T f ⋙ pullback T g ≅ pullback T (g ≫ f) :=
  NatIso.ofComponents (pullbackCompIso f g) (by
    intro A B H
    apply onSort_ext
    intro s
    rw [comp_onSort, comp_onSort, Functor.comp_map, pullback_onSort, pullback_onSort,
      pullback_onSort, pullbackCompIso_hom_onSort, pullbackCompIso_hom_onSort]
    exact (Scheme.Modules.pullbackComp g f).hom.naturality (onSort H s))

end

end SHIGURE.Reconstruction.SheafPolynomial.ModelTable
