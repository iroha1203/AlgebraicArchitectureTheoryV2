import Formal.SHIGURE.Part3.SemanticChanges.CanonicalPrimitiveInterpretations
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveIndexedDirectRestriction
import Formal.SHIGURE.Part3.SemanticChanges.ComparisonContextNames

/-!
# Restriction of the actual six-equation presentations

The full carrier image is identified with the written variable symbols
satisfying the six equations for the selected interpretation. The two
reference coordinates determine its shared components. A retained symbol
is computed by taking a literal projection of this family.

## Implementation notes

The image stores a raw carrier family and a proposition of occurrence on
a model arrow. Its inverse in the six-equation presentation simply reads
the variable components. A model witness is needed only to prove that
these projected values obey the written equations.
-/

open CategoryTheory

universe u v w t₀ t₁ h d k hp dp

noncomputable section

namespace SHIGURE.SemanticChanges.CanonicalPrimitiveDirectRestriction

open PrimitiveDirectRestriction CanonicalPrimitive

section Images

variable {E F E' F' C : Type*} [Category* E] [Category* F] [Category* E']
variable [Category* F'] [Category* C] {S T : Type*}

/-- Carrier images in any chart of actual model functors. In the indexed
carrier chart this is the image used by the indexed direct functor. -/
abbrev CarrierImage (X : E ⥤ (S → C)) (Y : F ⥤ (S → C)) (P : F ⥤ E)
    (v : P ⋙ X ≅ Y) (A : E) (B : F) :=
  {H : X.obj A ⟶ Y.obj B // ∃ g : A ⟶ P.obj B, X.map g ≫ v.hom.app B = H}

/-- The direct expression on actual carrier images, whose occurrence
follows from the actual model action and its specified pullback comparison. -/
def restrictImage {X : E ⥤ (S → C)} {Y : F ⥤ (S → C)}
    {U : E' ⥤ (T → C)} {V : F' ⥤ (T → C)} {P : F ⥤ E} {P' : F' ⥤ E'}
    {L : E ⥤ E'} {R : F ⥤ F'} {e : T → S}
    (q : Retains X U L e) (p : Retains Y V R e) (v : P ⋙ X ≅ Y)
    (u : P' ⋙ U ≅ V) (χ : P ⋙ L ≅ R ⋙ P') (law : Compatible q p v u χ)
    {A : E} {B : F} (H : CarrierImage X Y P v A B) :
    CarrierImage U V P' u (L.obj A) (R.obj B) := by
  let raw : Comma X Y := ⟨A, B, H.val⟩
  refine ⟨((restrictRaw q p).obj raw).hom, ?_⟩
  obtain ⟨g, hg⟩ := H.property
  exact ⟨_, represents_restrict q p v u χ law raw g hg⟩

end Images

section ReferencedRestriction

variable {E F K K' : Type*} [Category* E] [Category* F] [Category* K] [Category* K']
variable {Z : E ⥤ K} {Z' : F ⥤ K'} {M : K} {M' : K'}

/-- Change the reference object by an actual reduct on the fixed
vocabulary. Naturality on all model arrows uses its functoriality. -/
def changeReference (T : K ⥤ K') (τ : T.obj M ≅ M') :
    ReferencedPrimitiveModel Z M ⥤ ReferencedPrimitiveModel (Z ⋙ T) M' where
  obj A := ⟨A.endpoint, T.mapIso A.reference ≪≫ τ⟩
  map {A B} g := ⟨g.val, by
    change T.map (Z.map g.val) ≫ T.map B.reference.hom ≫ τ.hom =
      T.map A.reference.hom ≫ τ.hom
    rw [← Category.assoc, ← T.map_comp, g.property]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A commuting square of actual model reducts restricts referenced
endpoints, including when the context removes fixed declarations. -/
def referencedRestriction (L : E ⥤ F) (T : K ⥤ K') (τ : T.obj M ≅ M')
    (square : L ⋙ Z' ≅ Z ⋙ T) :
    ReferencedPrimitiveModel Z M ⥤ ReferencedPrimitiveModel Z' M' :=
  changeReference T τ ⋙ ReferencedPrimitiveModel.lift L square M'

end ReferencedRestriction

section Named

variable {S T : Signature.{u}} {C : Cat.{v,w}} {N : Type t₀} {O : Type t₁}
variable {r : StructureRule.{u,v,w,t₁,h,d} S C O} {rk : StructureRule.{u,v,w,t₀,h,d} T C N}
variable {n : SignatureNames T S} {inputs : SupportedInputComparison rk r n.onSort}
variable {K K' : Type*} [Category* K] [Category* K'] {Z : r.Category ⥤ K} {Z' : rk.Category ⥤ K'}
variable {M : K} {M' : K'}

/-- The named primitive reduct of a context gives the required carrier
law on its referenced endpoints. The component is calculated at the
original sort of the actual signature map. -/
def namedRetains (L : NamedPrimitiveReduct.Realization r rk n inputs) (T : K ⥤ K')
    (τ : T.obj M ≅ M') (square : L.reduct ⋙ Z' ≅ Z ⋙ T) :
    Retains (ReferencedPrimitiveModel.forget Z M ⋙ ruleCarriers r)
      (ReferencedPrimitiveModel.forget Z' M' ⋙ ruleCarriers rk)
      (referencedRestriction L.reduct T τ square) n.onSort where
  carrier A s := L.carrier A.endpoint s
  map_carrier g s := L.map_carrier g.val s

end Named

section Fixed

open PrimitiveComparisonSquares

variable {S T : Theory.{u}} {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁} {N : Type k}
variable {r₀ : StructureRule.{u,v,w,t₀,h,d} S.signature C O₀}
variable {r₁ : StructureRule.{u,v,w,t₁,h,d} T.signature C O₁}
variable {sh : SharedSignature S.signature T.signature}
variable {rk : StructureRule.{u,v,w,k,h,d} sh.signature C N}
variable {DL : SupportedInputComparison rk r₀ sh.left.onSort}
variable {DR : SupportedInputComparison rk r₁ sh.right.onSort}
variable {L : NamedPrimitiveReduct.Realization r₀ rk sh.left DL}
variable {R : NamedPrimitiveReduct.Realization r₁ rk sh.right DR}
variable {i : Interpretation S T} {tests : StructureInputPoints.{u,v,w,t₁,hp,dp,h,d} r₁}
variable {P : r₁.Category ⥤ r₀.Category} (I : InterpretationData L R P i tests) (M : rk.Category)

/-- Read the displayed endpoint carriers before making comparisons. -/
abbrev sourceCarriers := ReferencedPrimitiveModel.forget L.reduct M ⋙ ruleCarriers r₀

/-- Read the reindexed target family at the actual translated sort names. -/
abbrev targetCarriers := (ReferencedPrimitiveModel.forget R.reduct M ⋙ ruleCarriers r₁) ⋙
  select C i.onSort

/-- The chart for the genuine referenced pullback is obtained from the
actual theory pullback action at the underlying model. -/
def referencedCoordinates :
    ReferencedPrimitiveModel.lift P I.reference.comparison M ⋙ sourceCarriers (L := L) M ≅
      targetCarriers (R := R) (i := i) M := by
  let law : Retains (ReferencedPrimitiveModel.forget R.reduct M ⋙ ruleCarriers r₁)
      (sourceCarriers (L := L) M) (ReferencedPrimitiveModel.lift P I.reference.comparison M) i.onSort :=
    { carrier := fun B s => I.carrier B.endpoint s
      map_carrier := fun g s => I.pull_map g.val s }
  exact law.coordinates

/-- The actual strict fiber as independent full-carrier maps occurring on
referenced model arrows in the selected interpretation. -/
abbrev FixedImage (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M) :=
  CarrierImage (sourceCarriers (L := L) M) (targetCarriers (R := R) (i := i) M)
    (ReferencedPrimitiveModel.lift P I.reference.comparison M) (referencedCoordinates I M) A B

variable {M}

/-- The six-equation presentation of a genuine interpretation is precisely
its carrier image. The forward and inverse object formulas use the
shared reference extension and the original variable projection. -/
def sixImageEquiv (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M) :
    {H // I.reference.SixEquations I.target A B H} ≃ FixedImage I M A B where
  toFun H := ⟨I.reference.components A B H.val, by
    obtain ⟨g, hg⟩ := (I.reference.six_iff_exists_components I.target I.agreement A B H.val).mp H.property
    exact ⟨g, funext hg⟩⟩
  invFun H := ⟨fun s => H.val s.val, by
    obtain ⟨g, hg⟩ := H.property
    apply (I.reference.six_iff_exists I.target I.agreement A B _).mpr
    exact ⟨g, fun s => congrFun hg s.val⟩⟩
  left_inv H := Subtype.ext (funext (I.reference.components_variable A B H.val))
  right_inv H := by
    apply Subtype.ext
    obtain ⟨g, hg⟩ := H.property
    change I.reference.components A B (fun s => H.val s.val) = H.val
    rw [← hg]
    funext s
    exact congrFun (I.reference.components_of_hom A B g) s

/-- The raw expression supplied to restriction by a genuine six-equation
object is exactly its reference completion at every original source sort. -/
theorem sixImageEquiv_component (A : ReferencedPrimitiveModel L.reduct M)
    (B : ReferencedPrimitiveModel R.reduct M)
    (H : {H // I.reference.SixEquations I.target A B H}) (s : S.signature.SortType) :
    ((sixImageEquiv I A B) H).val s = I.reference.components A B H.val s := rfl

/-- Given an actual restricted semantic chart, the independent retained
symbols obey its original six equations. The supplied large-context
carrier image may come directly from `sixImageEquiv`. -/
def restrictToSix {E F : Type*} [Category* E] [Category* F] {S₀ : Type*}
    {X : E ⥤ (S₀ → C)} {Y : F ⥤ (S₀ → C)} {Q : F ⥤ E} (v : Q ⋙ X ≅ Y)
    {L₀ : E ⥤ ReferencedPrimitiveModel L.reduct M}
    {L₁ : F ⥤ ReferencedPrimitiveModel R.reduct M} {e : S.signature.SortType → S₀}
    (q : Retains X (sourceCarriers (L := L) M) L₀ e)
    (p : Retains Y (targetCarriers (R := R) (i := i) M) L₁ e)
    (χ : Q ⋙ L₀ ≅ L₁ ⋙ ReferencedPrimitiveModel.lift P I.reference.comparison M)
    (law : Compatible q p v (referencedCoordinates I M) χ)
    {A : E} {B : F} (H : CarrierImage X Y Q v A B) :
    {K // I.reference.SixEquations I.target (L₀.obj A) (L₁.obj B) K} :=
  (sixImageEquiv I _ _).symm (restrictImage q p v _ χ law H)

/-- A variable in the actual small presentation reads the given symbol
at the named large-context index, with both required carrier casts. -/
theorem restrictToSix_variable {E F : Type*} [Category* E] [Category* F] {S₀ : Type*}
    {X : E ⥤ (S₀ → C)} {Y : F ⥤ (S₀ → C)} {Q : F ⥤ E} (v : Q ⋙ X ≅ Y)
    {L₀ : E ⥤ ReferencedPrimitiveModel L.reduct M}
    {L₁ : F ⥤ ReferencedPrimitiveModel R.reduct M} {e : S.signature.SortType → S₀}
    (q : Retains X (sourceCarriers (L := L) M) L₀ e)
    (p : Retains Y (targetCarriers (R := R) (i := i) M) L₁ e)
    (χ : Q ⋙ L₀ ≅ L₁ ⋙ ReferencedPrimitiveModel.lift P I.reference.comparison M)
    (law : Compatible q p v (referencedCoordinates I M) χ)
    {A : E} {B : F} (H : CarrierImage X Y Q v A B) (s : sh.VariableSort) :
    (restrictToSix I v q p χ law H).val s =
      eqToHom (q.carrier A s.val) ≫ H.val (e s.val) ≫ eqToHom (p.carrier B s.val).symm := rfl

end Fixed

section SupportedNames

open DeclarationContext.Selected

variable {P Q : PrimitivePresentation.{u}} {S : SharedSignature P.signature Q.signature}
variable {i : Interpretation P.theory Q.theory} (U V : ComparisonContext.Pair S i)
variable {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁} {N : Type k}
variable {r₀ : StructureRule.{u,v,w,t₀,h,d} (signature V.source) C O₀}
variable {r₁ : StructureRule.{u,v,w,t₁,h,d} (signature V.target) C O₁}
variable {rk : StructureRule.{u,v,w,k,h,d} V.shared.signature C N}
variable {DL : SupportedInputComparison rk r₀ V.shared.left.onSort}
variable {DR : SupportedInputComparison rk r₁ V.shared.right.onSort}
variable {L : NamedPrimitiveReduct.Realization r₀ rk V.shared.left DL}
variable {R : NamedPrimitiveReduct.Realization r₁ rk V.shared.right DR}
variable {pull : r₁.Category ⥤ r₀.Category} {tests : StructureInputPoints.{u,v,w,t₁,hp,dp,h,d} r₁}

/-- In a supported pair the retained declaration is the very comparison
symbol whose value supplies the direct restriction. The larger symbol
is still variable because the fixed range is reflected by inclusion. -/
theorem supported_variable
    {car : PullbackCarrierIdentification r₀ r₁ pull V.representative.onSort}
    (D : SharedPullback (sh := V.shared) (rk := rk) (r₀ := r₀) (r₁ := r₁)
      (DL := DL) (DR := DR) L R car)
    (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target) {M : rk.Category}
    (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (H : ∀ s : V.shared.VariableSort, r₀.carrier A.endpoint s.val ⟶
      r₁.carrier B.endpoint (V.representative.onSort s.val)) (s : U.shared.VariableSort) :
    (U.inclusion V j₀ j₁).onTotal (comparisonSymbol U.shared U.representative.onSort s) =
      comparisonSymbol V.shared V.representative.onSort (U.includeVariable V j₀ s) ∧
      D.components (M := M) A B H ((namesOfLE j₀).onSort s.val) =
        H (U.includeVariable V j₀ s) :=
  ⟨U.inclusion_symbol V j₀ j₁ s,
    D.components_variable (M := M) A B H (U.includeVariable V j₀ s)⟩

end SupportedNames

end SHIGURE.SemanticChanges.CanonicalPrimitiveDirectRestriction
