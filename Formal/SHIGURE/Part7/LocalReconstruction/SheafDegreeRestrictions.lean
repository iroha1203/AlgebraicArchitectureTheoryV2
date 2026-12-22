import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialRestrictions
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputFiniteness
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientMapPullback

/-! # Inherited degrees under supported declaration restriction

## Implementation notes

For the named restrictions of Theorem 22.2a(3), the operation at each
retained slot is obtained by linear reindexing of its actual input sheaf.
Reindex the typed projection tuple, so repeated positions and the empty
tuple need no special arity arguments. The natural-map degree theorem
then gives the required bound from the ambient one. This argument avoids
a separate translated-term hypothesis for declaration inclusions.
We first restrict squares of arbitrary functors to full subcategories.
This avoids normalizing iterated sheaf functors and lets the affine
projective models use precisely the same comparison maps.
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PolynomialRealizations
  SemanticChanges SchemeDescent DeclarationContext

noncomputable section

variable {X Y Z : Scheme.{u}}

namespace Selection

variable {ι κ : Type u}

/-- Combine a tuple of linear maps into a map to the actual input module. -/
private def collectInputs (E : κ → X.Modules) (Γ : List κ) (D : X.Modules)
    (p : Assignment (fun s => D ⟶ E s) Γ) : D ⟶ polynomialInputModule E Γ := by
  let A := fun v : (Σ s, Var Γ s) => E v.1
  letI : HasBiproduct A := HasBiproduct.of_hasCoproduct _
  exact Pi.lift (fun v : (Σ s, Var Γ s) => p v.2) ≫ (biproductIso A).hom

/-- The indicated position recovers exactly its assigned component map. -/
private theorem collectInputs_projection (E : κ → X.Modules) (Γ : List κ) (D : X.Modules)
    (p : Assignment (fun s => D ⟶ E s) Γ) {s : κ} (i : Var Γ s) :
    collectInputs E Γ D p ≫
      inputCoproductProjection (fun v : (Σ t, Var Γ t) => E v.1) ⟨s, i⟩ = p i := by
  let A := fun v : (Σ t, Var Γ t) => E v.1
  letI : HasBiproduct A := HasBiproduct.of_hasCoproduct _
  change (Pi.lift (fun v : (Σ t, Var Γ t) => p v.2) ≫ (biproductIso A).hom) ≫
    (biproductIso A).inv ≫ Pi.π A ⟨s, i⟩ = p i
  rw [Category.assoc, Iso.hom_inv_id_assoc, Pi.lift_π]

/-- Each original input projection, before applying a change of names. -/
private def projections (E : ι → X.Modules) (Γ : List ι) :
    Assignment (fun s => polynomialInputModule E Γ ⟶ E s) Γ :=
  ⟨fun {s} v => inputCoproductProjection (fun i : (Σ t, Var Γ t) => E i.1) ⟨s, v⟩⟩

/-- The actual linear map retyping the ordered input positions along a sort map. -/
def reindex (f : ι → κ) (E : κ → X.Modules) (Γ : List ι) :
    polynomialInputModule (E ∘ f) Γ ⟶ polynomialInputModule E (Γ.map f) :=
  collectInputs E (Γ.map f) (polynomialInputModule (E ∘ f) Γ)
    (Assignment.mapSorts (X := fun s => polynomialInputModule (E ∘ f) Γ ⟶ E s) f
      (projections (E ∘ f) Γ))

/-- Reading this map on a test gives precisely the Part 1 operation on assignments. -/
theorem reindex_apply (f : ι → κ) (E : κ → X.Modules) (Γ : List ι)
    {W : Scheme.{u}} (g : W ⟶ X) (x : ModulePoint (polynomialInputModule (E ∘ f) Γ) g) :
    polynomialInputPointEquiv E (Γ.map f) g
        (x ≫ (Scheme.Modules.pullback g).map (reindex f E Γ)) =
      Assignment.mapSorts (X := fun s => ModulePoint (E s) g) f
        (polynomialInputPointEquiv (E ∘ f) Γ g x) := by
  apply Assignment.ext_mapSorts f
  intro s i
  rw [Assignment.mapSorts_apply, polynomialInputPointEquiv_apply, polynomialInputPointEquiv_apply,
    Category.assoc, ← Functor.map_comp, reindex, collectInputs_projection,
    Assignment.mapSorts_apply]
  rfl

/-- An arbitrary declaration with retained arity inherits the bound on
its original operation, by linear precomposition on the input sheaf. -/
theorem inherited (f : ι → κ) (E : κ → X.Modules) (hE : ∀ s, IsFiniteLocallyFreeModule (E s))
    {a : Arity ι} {b : Arity κ} (shape : ⟨a.inputs.map f, f a.output⟩ = b)
    (G : SheafNaturalMap (polynomialInputModule E b.inputs) (E b.output))
    (K : SheafNaturalMap (polynomialInputModule (E ∘ f) a.inputs) (E (f a.output)))
    {d : ℕ} (bound : HasSheafDegreeLE _ _ d G)
    (values : ∀ (W : Scheme.{u}) (g : W ⟶ X)
      (xs : Assignment (fun s => ModulePoint (E (f s)) g) a.inputs),
      K.app W g ((polynomialInputPointEquiv (E ∘ f) a.inputs g).symm xs) =
        cast (congrArg (fun c : Arity κ => ModulePoint (E c.output) g) shape.symm)
          (G.app W g ((polynomialInputPointEquiv E b.inputs g).symm
            (congrArg Arity.inputs shape ▸
              Assignment.mapSorts (X := fun s => ModulePoint (E s) g) f xs)))) :
    HasSheafDegreeLE _ _ d K := by
  subst b
  have op : K = (SheafNaturalMap.ofModuleHom (reindex f E a.inputs)).comp G := by
    apply SheafNaturalMap.ext
    intro W g x
    have e := values W g (polynomialInputPointEquiv (E ∘ f) a.inputs g x)
    change K.app W g ((polynomialInputPointEquiv (E ∘ f) a.inputs g).symm
      (polynomialInputPointEquiv (E ∘ f) a.inputs g x)) =
      G.app W g ((polynomialInputPointEquiv E (a.inputs.map f) g).symm
        (Assignment.mapSorts (X := fun s => ModulePoint (E s) g) f
          (polynomialInputPointEquiv (E ∘ f) a.inputs g x))) at e
    rw [Equiv.symm_apply_apply, ← reindex_apply, Equiv.symm_apply_apply] at e
    exact e
  rw [op]
  exact bound.precomp _ (polynomialInputModule_finiteLocallyFree E _ hE)
    (polynomialInputModule_finiteLocallyFree (E ∘ f) _ (fun s => hE (f s))) (hE _) d

variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

/-- Restrict the degree labels by the same names that restrict the primitive tables. -/
def degrees (h : U ≤ V) (d : SheafPolynomialDegreeBounds (Selected.signature V)) :
    SheafPolynomialDegreeBounds (Selected.signature U) where
  total f := d.total ((Selected.namesOfLE h).onTotal f)
  quantity q := d.quantity ((Selected.namesOfLE h).onQuantity q)

variable [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]

/-- Every named operation and quantity of the actual restricted model
inherits the indicated ambient bound. -/
theorem context_degrees (h : U ≤ V) (A : LocallyFreePolynomialModels X (Selected.theory V))
    {d : SheafPolynomialDegreeBounds (Selected.signature V)} (hd : A.str.HasDegreeBounds d) :
    ((SheafContextFamilies.contextRestrictionFunctor h).obj A).str.HasDegreeBounds (degrees h d) := by
  let n := Selected.namesOfLE h
  have hf (s) := (A.2.property.1 s).1
  constructor
  · intro op
    apply inherited n.onSort A.str.carrier hf (a := (Selected.signature U).totalArity op)
      (n.totalArity op) _ _ (hd.1 (n.onTotal op))
    intro W g xs
    have he := congr_arg_heq (fun B : Structure (Selected.signature U) => B.total)
      (SheafContextFamilies.contextRestriction_nativeStructure h A W g)
    exact (congrFun (congrFun (eq_of_heq he) op) xs).trans
      (n.restrict_total_apply (A.toModel W g).obj op xs)
  · intro q
    apply inherited n.onSort A.str.carrier hf (a := (Selected.signature U).quantityArity q)
      (n.quantityArity q) _ _ (hd.2 (n.onQuantity q))
    intro W g xs
    have he := congr_arg_heq (fun B : Structure (Selected.signature U) => B.quantity)
      (SheafContextFamilies.contextRestriction_nativeStructure h A W g)
    exact (congrFun (congrFun (eq_of_heq he) q) xs).trans
      (n.restrict_quantity_apply (A.toModel W g).obj q xs)

end Selection

/-- Lift any comparison between functors into a full subcategory without
altering its components. This also applies to the affine module tables. -/
def liftComparison {C D : Type*} [Category C] [Category D] {P : ObjectProperty D}
    {F G : C ⥤ P.FullSubcategory} (e : F ⋙ P.ι ≅ G ⋙ P.ι) : F ≅ G :=
  (P.fullyFaithfulι.whiskeringRight C).preimageIso e

section Comparisons

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]

/-- Restrict a unit comparison at the level of abstract full subcategories. -/
def retainUnit (p : ObjectProperty A) {F : A ⥤ A} (e : F ≅ 𝟭 A)
    (h : ∀ a : p.FullSubcategory, p (F.obj a.obj)) :
    p.lift (p.ι ⋙ F) h ≅ 𝟭 _ :=
  liftComparison (Functor.isoWhiskerLeft p.ι e)

/-- The comparison of a composite needs only preservation of the
three predicates by the three indicated functors. -/
def retainComposite (p : ObjectProperty A) (q : ObjectProperty B) (r : ObjectProperty C)
    {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} (e : F ⋙ G ≅ H)
    (hF : ∀ a : p.FullSubcategory, q (F.obj a.obj))
    (hG : ∀ b : q.FullSubcategory, r (G.obj b.obj))
    (hH : ∀ a : p.FullSubcategory, r (H.obj a.obj)) :
    q.lift (p.ι ⋙ F) hF ⋙ r.lift (q.ι ⋙ G) hG ≅ r.lift (p.ι ⋙ H) hH :=
  liftComparison (Functor.isoWhiskerLeft p.ι e)

/-- Restrict the entire comparison square before inserting the actual presentations. -/
def retainSquare (p : ObjectProperty A) (q : ObjectProperty B)
    (r : ObjectProperty C) (s : ObjectProperty D)
    {F : A ⥤ B} {G : B ⥤ D} {H : A ⥤ C} {K : C ⥤ D} (e : F ⋙ G ≅ H ⋙ K)
    (hF : ∀ a : p.FullSubcategory, q (F.obj a.obj))
    (hG : ∀ b : q.FullSubcategory, s (G.obj b.obj))
    (hH : ∀ a : p.FullSubcategory, r (H.obj a.obj))
    (hK : ∀ c : r.FullSubcategory, s (K.obj c.obj)) :
    q.lift (p.ι ⋙ F) hF ⋙ s.lift (q.ι ⋙ G) hG ≅
      r.lift (p.ι ⋙ H) hH ⋙ s.lift (r.ι ⋙ K) hK :=
  liftComparison (Functor.isoWhiskerLeft p.ι e)

end Comparisons

namespace ModelTable

open Selection

variable {P : PrimitivePresentation.{u}} [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {U V W : DeclarationContext P}

/-- The same rank and degree labels survive any change of coefficient scheme. -/
theorem pullback_degrees {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (f : Y ⟶ X) (A : ModelTable X T) (h : tableCondition X T rank d A) :
    tableCondition Y T rank d ((pullback T f).obj A) :=
  ⟨h.1, (Primitives.bounded_read_iff (A.assemble.pullback f).str d).mpr
    (SheafPolynomialStructure.HasDegreeBounds.pullback f (fun s => (A.carrierRank s).1) d
      ((A.data.bounded_iff d).mp h.2))⟩

/-- Coefficient pullback on the original full bounded subcategory. -/
def boundedPullback (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature)
    (f : Y ⟶ X) : Bounded X T rank d ⥤ Bounded Y T rank d :=
  (tableCondition Y T rank d).lift ((tableCondition X T rank d).ι ⋙ pullback T f)
    fun A => pullback_degrees f A.obj A.property

/-- Restrict the original coefficient unit isomorphism to all admissible tables. -/
def boundedPullbackId (X : Scheme.{u}) (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    boundedPullback T rank d (𝟙 X) ≅ 𝟭 _ :=
  retainUnit (tableCondition X T rank d) (pullbackId (T := T) X)
    (fun A => pullback_degrees (𝟙 _) A.obj A.property)

/-- The same composition comparison applies after imposing independent degree caps. -/
def boundedPullbackComp (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature)
    (f : Y ⟶ X) (g : Z ⟶ Y) :
    boundedPullback T rank d f ⋙ boundedPullback T rank d g ≅ boundedPullback T rank d (g ≫ f) :=
  retainComposite (tableCondition X T rank d) (tableCondition Y T rank d)
    (tableCondition Z T rank d) (pullbackComp (T := T) f g)
    (fun A => pullback_degrees f A.obj A.property)
    (fun A => pullback_degrees g A.obj A.property)
    (fun A => pullback_degrees (g ≫ f) A.obj A.property)

/-- The degree and rank requirements hold on the retained primitive graphs. -/
theorem restriction_degrees (h : U ≤ V) {rank : Selected.SortName V → ℕ}
    {d : SheafPolynomialDegreeBounds (Selected.signature V)}
    (A : ModelTable X (Selected.theory V)) (ha : tableCondition X (Selected.theory V) rank d A) :
    tableCondition X (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d)
      ((restriction X h).obj A) :=
  ⟨congrArg (fun r => r ∘ (Selected.namesOfLE h).onSort) ha.1,
    (Primitives.bounded_read_iff
      ((SheafContextFamilies.contextRestrictionFunctor h).obj A.assemble).str _).mpr
      (context_degrees h A.assemble ((A.data.bounded_iff d).mp ha.2))⟩

/-- Support restriction retains every original slot with its actual rank
and degree cap, without an additional preservation assumption. -/
def boundedRestriction (X : Scheme.{u}) (h : U ≤ V) (rank : Selected.SortName V → ℕ)
    (d : SheafPolynomialDegreeBounds (Selected.signature V)) :
    Bounded X (Selected.theory V) rank d ⥤
      Bounded X (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d) :=
  (tableCondition X (Selected.theory U) _ _).lift
    ((tableCondition X (Selected.theory V) rank d).ι ⋙ restriction X h)
      fun A => restriction_degrees h A.obj A.property

/-- Retaining every name acts by the same bounded identity. -/
def boundedRestrictionId (X : Scheme.{u}) (U : DeclarationContext P) (rank : Selected.SortName U → ℕ)
    (d : SheafPolynomialDegreeBounds (Selected.signature U)) :
    boundedRestriction X (le_refl U) rank d ≅ 𝟭 _ :=
  retainUnit (tableCondition X (Selected.theory U) rank d) (eqToIso (restriction_id X U))
    (fun A => restriction_degrees (le_refl U) A.obj A.property)

/-- Two successive inclusions preserve exactly the degree labels of the direct restriction. -/
def boundedRestrictionComp (X : Scheme.{u}) (h : U ≤ V) (k : V ≤ W)
    (rank : Selected.SortName W → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature W)) :
    boundedRestriction X k rank d ⋙
      boundedRestriction X h (rank ∘ (Selected.namesOfLE k).onSort) (degrees k d) ≅
      boundedRestriction X (h.trans k) rank d :=
  retainComposite (tableCondition X (Selected.theory W) rank d)
    (tableCondition X (Selected.theory V) (rank ∘ (Selected.namesOfLE k).onSort) (degrees k d))
    (tableCondition X (Selected.theory U) (rank ∘ (Selected.namesOfLE (h.trans k)).onSort)
      (degrees (h.trans k) d)) (eqToIso (restriction_comp X h k))
    (fun A => restriction_degrees k A.obj A.property)
    (fun A => restriction_degrees h A.obj A.property)
    (fun A => restriction_degrees (h.trans k) A.obj A.property)

/-- Theorem 22.2a(3). Coefficient change commutes with supported declaration
restriction on all models and arrows at the prescribed ranks and bounds. -/
def boundedRestrictionChange (h : U ≤ V) (rank : Selected.SortName V → ℕ)
    (d : SheafPolynomialDegreeBounds (Selected.signature V)) (f : Y ⟶ X) :
    boundedRestriction X h rank d ⋙
      boundedPullback (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d) f ≅
      boundedPullback (Selected.theory V) rank d f ⋙ boundedRestriction Y h rank d :=
  retainSquare (tableCondition X (Selected.theory V) rank d)
    (tableCondition X (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d))
    (tableCondition Y (Selected.theory V) rank d)
    (tableCondition Y (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d))
    (eqToIso (restriction_pullback h f)) (fun A => restriction_degrees h A.obj A.property)
    (fun A => pullback_degrees f A.obj A.property)
    (fun A => pullback_degrees f A.obj A.property)
    (fun A => restriction_degrees h A.obj A.property)

/-- The comparison from a double restriction followed by pullback to
pullback followed by the direct restriction uses the original
composition comparison over the source scheme. -/
def boundedRestrictionCompChange (h : U ≤ V) (k : V ≤ W)
    (rank : Selected.SortName W → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature W))
    (f : Y ⟶ X) :
    (boundedRestriction X k rank d ⋙
      boundedRestriction X h (rank ∘ (Selected.namesOfLE k).onSort) (degrees k d)) ⋙
      boundedPullback (Selected.theory U) (rank ∘ (Selected.namesOfLE (h.trans k)).onSort)
        (degrees (h.trans k) d) f ≅
      boundedPullback (Selected.theory W) rank d f ⋙ boundedRestriction Y (h.trans k) rank d :=
  Functor.isoWhiskerRight (boundedRestrictionComp X h k rank d) _ ≪≫
    boundedRestrictionChange (h.trans k) rank d f

end ModelTable

end

end SHIGURE.Reconstruction.SheafPolynomial
