import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorMixedTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedFiberConsumers
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorGateExamples
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTotalComparisons
import Formal.SHIGURE.Part3.SemanticChanges.NativeTotalNerveConsumers

/-! # Whole fixed native reducts in the actual total category

The existing categorical fiber is applied after forming the native total
category. Ordinary edges retain every base arrow and every noninvertible
native map fixing the original whole reduct. The original doubling map
is rejected here, rather than merely in the isolated fixed-theory fiber.
-/

universe u v j h
noncomputable section
namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory Opposite

/-- Projection from the actual total category of a constant native row retains the whole native state map. -/
private def constantTotalProjection (J : Type j) [Category.{h} J]
    (C : Type u) [Category.{v} C] :
    TotalCategory (((Functor.const Jᵒᵖ).obj (Cat.of C)).toPseudoFunctor') ⥤ C where
  obj X := X.fiber
  map f := f.fiber
  map_id _ := rfl
  map_comp f g := by
    change f.fiber ≫ g.fiber ≫ 𝟙 _ = f.fiber ≫ g.fiber
    rw [Category.comp_id]

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory Opposite TensorRealization

variable {k : Type u} [CommRing k] {P Q : Presentation k} {K : Signature.{u}}
  {J : Type j} [Category.{h} J]

/-- Original named programs preserved literally by an interpretation give the native whole-reduct square. -/
theorem fixedNamedPullbackSquare (i : Interpretation P Q)
    (sourceNames : Subsignature K P.signature) (targetNames : Subsignature K Q.signature)
    (retained : i.toSubstitution.comp (Substitution.ofNames sourceNames.val) =
      Substitution.ofNames targetNames.val) (R : CommAlgCat.{u} k) :
    modelPullback i R ⋙ fixedReduct (P := P) sourceNames R = fixedReduct (P := Q) targetNames R := by
  have scalarRetained : (i.toSubstitution.mapScalars (algebraMap k R)).comp
      (Substitution.ofNames (k := R) sourceNames.val) =
      Substitution.ofNames (k := R) targetNames.val := by
    rw [← mapScalars_names sourceNames.val (algebraMap k R),
      ← mapScalars_comp_subst (Substitution.ofNames sourceNames.val) i.toSubstitution (algebraMap k R),
      retained, mapScalars_names]
  change (modelsProperty Q R).ι ⋙
    (pullback (i.toSubstitution.mapScalars (algebraMap k R)) ⋙
      pullback (Substitution.ofNames (k := R) sourceNames.val)) =
    (modelsProperty Q R).ι ⋙ pullback (Substitution.ofNames (k := R) targetNames.val)
  rw [pullback_comp, scalarRetained]

/-- The original program condition generates the actual pullback on whole fixed native fibers, for every fixed structure. -/
def fixedNamedPullback (i : Interpretation P Q)
    (sourceNames : Subsignature K P.signature) (targetNames : Subsignature K Q.signature)
    (retained : i.toSubstitution.comp (Substitution.ofNames sourceNames.val) =
      Substitution.ofNames targetNames.val) (R : CommAlgCat.{u} k) (data : TensorStructure R K) :
    FixedModels (P := Q) targetNames R data ⥤ FixedModels (P := P) sourceNames R data :=
  NativeFixedReduct.transport (fixedReduct (P := Q) targetNames R)
    (fixedReduct (P := P) sourceNames R) (modelPullback i R) (𝟭 _)
    (by simpa only [Functor.comp_id] using (fixedNamedPullbackSquare i sourceNames targetNames retained R).symm) data

/-- The actual constant theory row retains the original native Law-model category at every theory index. -/
abbrev constantNativeSemantics (J : Type j) [Category.{h} J] (R : CommAlgCat.{u} k) :=
  ((Functor.const Jᵒᵖ).obj (Cat.of (Models P R))).toPseudoFunctor'

/-- Whole reduct on the actual constant-row total category, retaining its native maps. -/
def constantTotalReduct (J : Type j) [Category.{h} J]
    (names : Subsignature K P.signature) (R : CommAlgCat.{u} k) :
    TotalCategory (constantNativeSemantics (P := P) J R) ⥤ TensorStructure R K :=
  NativeFixedReduct.constantTotalProjection J (Models P R) ⋙ fixedReduct (P := P) names R

/-- All native total objects with the original arbitrary whole tensor reduct fixed. -/
abbrev ConstantFixedTotal (J : Type j) [Category.{h} J]
    (names : Subsignature K P.signature) (R : CommAlgCat.{u} k) (data : TensorStructure R K) :=
  (constantTotalReduct (P := P) J names R).Fiber data

/-- An independent original fixed model is an actual total fiber object at every original index. -/
def constantFixedObject (names : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    (data : TensorStructure R K) (i : J) (A : FixedModels (P := P) names R data) :
    ConstantFixedTotal (P := P) J names R data := ⟨⟨i, A.val⟩, A.property⟩

/-- Every base arrow and every original fixed native H give a map of the actual total fiber. -/
def constantFixedEdge (names : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    (data : TensorStructure R K) {i l : J} (v : i ⟶ l)
    {A B : FixedModels (P := P) names R data} (H : A ⟶ B) :
    constantFixedObject names R data i A ⟶ constantFixedObject names R data l B :=
  ⟨⟨v, H.val⟩, (NativeFixedReduct.fixes_iff (constantTotalReduct (P := P) J names R) _ _ _).1
    ((NativeFixedReduct.fixes_iff (fixedReduct (P := P) names R) A B H.val).2 H.property)⟩

/-- Reading any fixed total map retains its whole original base arrow and native fixed H. -/
def constantFixedHomEquiv (names : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    (data : TensorStructure R K) (i l : J) (A B : FixedModels (P := P) names R data) :
    (constantFixedObject names R data i A ⟶ constantFixedObject names R data l B) ≃
      ((i ⟶ l) × (A ⟶ B)) where
  toFun f := ⟨f.val.base, ⟨f.val.fiber,
    (NativeFixedReduct.fixes_iff (fixedReduct (P := P) names R) A B _).1
      ((NativeFixedReduct.fixes_iff (constantTotalReduct (P := P) J names R) _ _ _).2 f.property)⟩⟩
  invFun f := constantFixedEdge names R data f.1 f.2
  left_inv f := by
    apply Subtype.ext
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
    change f.val.fiber = f.val.fiber ≫ 𝟙 _
    exact (Category.comp_id _).symm
  right_inv f := by
    rcases f with ⟨v, H⟩
    rfl

namespace NativeFixedTotalGate
open NativeGateExamples

/-- The original one-index test retains the actual nonempty fixed primitive vocabulary. -/
abbrev Index := Discrete PUnit

/-- The original integral coefficient algebra, with no change to its scalar map. -/
abbrev scalars : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℤ

/-- The entire original shared primitive structure, before forming any total fiber. -/
abbrev sharedData : TensorStructure scalars fixedSignature :=
  (fixedReduct (P := theory) fixedNames scalars).obj (model scalars)

/-- The original fixed integral model is an actual object of the total fixed-reduct category. -/
def object : ConstantFixedTotal (P := theory) Index fixedNames scalars sharedData :=
  constantFixedObject (P := theory) (J := Index) fixedNames scalars sharedData
    (show Index from Discrete.mk PUnit.unit) (fixedObject scalars)

/-- The original noninjective variable collapse enters the same actual total category while the entire shared primitive stays fixed. -/
def positive : object ⟶ object :=
  constantFixedEdge (P := theory) (J := Index) (A := fixedObject scalars) (B := fixedObject scalars)
    fixedNames scalars sharedData (𝟙 (show Index from Discrete.mk PUnit.unit)) (fixedMap scalars 0 3)

/-- The positive actual total map retains the whole original noninjective native map. -/
theorem positive_native : positive.val.fiber = (fixedMap scalars 0 3).val := rfl

/-- Doubling the original fixed carrier cannot enter this actual mixed/total fiber. -/
theorem wrongFixedMap_total_rejected : ¬ ∃ H : object ⟶ object, H.val.fiber = wrongFixedMap := by
  rintro ⟨H, equal⟩
  apply wrongFixedMap_rejected
  have fixed := (NativeFixedReduct.fixes_iff
    (constantTotalReduct (P := theory) Index fixedNames scalars) _ _ H.val).2 H.property
  change (fixedReduct (P := theory) fixedNames scalars).map H.val.fiber ≫ 𝟙 _ = 𝟙 _ at fixed
  rw [equal] at fixed
  exact fixed

end NativeFixedTotalGate
end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory CategoryTheory.Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The native-first cell retains the original Cat equality transport.
The comparison uses only the existing generic transport and iso round trip,
before any native model or coefficient is substituted. -/
private theorem ordinary_cell_eq_transport {C D : Cat.{v,u}} {F G : C ⟶ D} (p : F = G) :
    Cat.Hom.isoMk (eqToIso (congrArg Cat.Hom.toFunctor p)) = eqToIso p := by
  calc
    _ = Cat.Hom.isoMk (Cat.Hom.toNatIso (eqToIso p)) :=
      congrArg Cat.Hom.isoMk (TheoryRows.natIso_transport p).symm
    _ = _ := Cat.Hom.isoMk_toNatIso _

/-- An original ordinary natural transformation supplies its existing strict strong transformation. -/
def ordinaryChange {I : Type j} [Category.{h} I]
    {F G : I ⥤ Cat.{v,u}} (α : F ⟶ G) : F.toPseudoFunctor' ⟶ G.toPseudoFunctor' where
  app X := α.app X.as
  naturality f := Cat.Hom.isoMk (eqToIso (congrArg Cat.Hom.toFunctor (α.naturality f.as)))
  naturality_naturality θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    have e : θ = 𝟙 _ := Subsingleton.elim _ _
    rw [e]
    simp
  naturality_id X := by
    rw [ordinary_cell_eq_transport (α.naturality (𝟙 X.as))]
    simp only [Functor.toPseudoFunctor'_mapId, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]
  naturality_comp f g := by
    rw [ordinary_cell_eq_transport (α.naturality (f.as ≫ g.as)),
      ordinary_cell_eq_transport (α.naturality f.as),
      ordinary_cell_eq_transport (α.naturality g.as)]
    simp only [Functor.toPseudoFunctor'_mapComp, Strict.associator_eqToIso, eqToIso.hom,
      eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- The original ordinary total functor with its object field written directly.

Implementation notes: the object is the same original index and component image;
its map and both functor laws are reused literally from the existing factory.
Writing the object before native substitution keeps Hom endpoint checking from
opening the whole strong-transformation factory. The equality below is `rfl`. -/
def canonicalOrdinaryMap
    {I : Type j} [Category.{h} I] {F G : Iᵒᵖ ⥤ Cat.{v,u}}
    (α : F ⟶ G) : TotalCategory F.toPseudoFunctor' ⥤ TotalCategory G.toPseudoFunctor' where
  obj X := ⟨X.base, (α.app (op X.base)).toFunctor.obj X.fiber⟩
  map H := (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map H
  map_id X := (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map_id X
  map_comp H K := (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map_comp H K

/-- Before any native category or model is supplied, the direct-object
constructor is definitionally the entire original functor, including its map. -/
theorem canonicalOrdinaryMap_eq
    {I : Type j} [Category.{h} I] {F G : Iᵒᵖ ⥤ Cat.{v,u}}
    (α : F ⟶ G) :
    canonicalOrdinaryMap α = Pseudofunctor.CoGrothendieck.map (ordinaryChange α) := rfl

/-- The ordinary CoGrothendieck map reads its whole native state with exactly
one equality transport from the original ordinary naturality square. -/
theorem ordinaryTotalMap_fiber
    {I : Type j} [Category.{h} I] {F G : Iᵒᵖ ⥤ Cat.{v,u}}
    (α : F ⟶ G) {X Y : Pseudofunctor.CoGrothendieck F.toPseudoFunctor'} (H : X ⟶ Y) :
    ((Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map H).fiber =
      (α.app (op X.base)).toFunctor.map H.fiber ≫
        eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor (α.naturality H.base.op)) Y.fiber) := by
  change (α.app (op X.base)).toFunctor.map H.fiber ≫
      (Cat.Hom.isoMk (eqToIso (congrArg Cat.Hom.toFunctor
        (α.naturality H.base.op)))).hom.toNatTrans.app Y.fiber = _
  rw [ordinary_cell_eq_transport (α.naturality H.base.op)]
  change (α.app (op X.base)).toFunctor.map H.fiber ≫
      (eqToHom (α.naturality H.base.op)).toNatTrans.app Y.fiber = _
  rw [Cat.eqToHom_app]


/-- The existing CoGrothendieck map followed by the constant projection reads the entire original shared reduct. -/
def ordinaryTotalReduct {J : Type j} [Category.{h} J]
    (F : Jᵒᵖ ⥤ Cat.{v,u}) (C : Type u) [Category.{v} C]
    (α : F ⟶ (Functor.const Jᵒᵖ).obj (Cat.of C)) : TotalCategory F.toPseudoFunctor' ⥤ C :=
  Pseudofunctor.CoGrothendieck.map (ordinaryChange α) ⋙ constantTotalProjection J C

/-- The whole original total reduct map is computed before instantiating the native model category or its fixed data. -/
theorem ordinary_total_reduct_map {J : Type j} [Category.{h} J]
    (F : Jᵒᵖ ⥤ Cat.{v,u}) (C : Type u) [Category.{v} C]
    (α : F ⟶ (Functor.const Jᵒᵖ).obj (Cat.of C))
    {X Y : TotalCategory F.toPseudoFunctor'} (H : X ⟶ Y) :
    (ordinaryTotalReduct F C α).map H =
      (α.app (op X.base)).toFunctor.map H.fiber ≫
        (eqToIso (α.naturality H.base.op)).hom.toNatTrans.app Y.fiber := by
  change ((Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map H).fiber = _
  simpa only [eqToIso.hom, Cat.eqToHom_app] using ordinaryTotalMap_fiber α H

/-- The original native vertical arrow uses precisely the existing pseudofunctor unit. -/
def verticalArrow {J : Type j} [Category.{h} J] (F : Jᵒᵖ ⥤ Cat.{v,u})
    (i : J) {A B : F.obj (op i)} (H : A ⟶ B) :
    (⟨i,A⟩ : TotalCategory F.toPseudoFunctor') ⟶ ⟨i,B⟩ :=
  ⟨𝟙 i, H ≫ (F.toPseudoFunctor'.mapId (.mk (op i))).inv.toNatTrans.app B⟩

/-- Functoriality on the original total identity cancels the unit when reading any original native map. -/
theorem ordinaryTotalReduct_vertical {J : Type j} [Category.{h} J]
    (F : Jᵒᵖ ⥤ Cat.{v,u}) (C : Type u) [Category.{v} C]
    (α : F ⟶ (Functor.const Jᵒᵖ).obj (Cat.of C))
    (i : J) {A B : F.obj (op i)} (H : A ⟶ B) :
    (ordinaryTotalReduct F C α).map (verticalArrow F i H) = (α.app (op i)).toFunctor.map H := by
  have cancel := (ordinaryTotalReduct F C α).map_id (⟨i,B⟩ : TotalCategory F.toPseudoFunctor')
  change (α.app (op i)).toFunctor.map
      ((F.toPseudoFunctor'.mapId (.mk (op i))).inv.toNatTrans.app B) ≫
      ((ordinaryChange α).naturality (𝟙 i).op.toLoc).hom.toNatTrans.app B = 𝟙 _ at cancel
  change (α.app (op i)).toFunctor.map
      (H ≫ (F.toPseudoFunctor'.mapId (.mk (op i))).inv.toNatTrans.app B) ≫
      ((ordinaryChange α).naturality (𝟙 i).op.toLoc).hom.toNatTrans.app B = _
  simp only [Cat.Hom.id_toFunctor, Functor.id_obj] at cancel
  rw [Functor.map_comp, Category.assoc, cancel]
  exact @Category.comp_id C _ _ _ ((α.app (op i)).toFunctor.map H)

/-- Every whole isomorphism fixing the original reduct lifts with its original inverse to the existing fiber. -/
def fiberIso {C : Type u} [Category.{v} C] {D : Type j} [Category.{h} D]
    (p : C ⥤ D) {d : D} {A B : p.Fiber d} (e : A.val ≅ B.val) (fixed : Fixes p A B e.hom) : A ≅ B := by
  letI := (fixes_iff p A B e.hom).1 fixed
  exact {
    hom := ⟨e.hom, inferInstance⟩
    inv := ⟨e.inv, inferInstance⟩
    hom_inv_id := Subtype.ext e.hom_inv_id
    inv_hom_id := Subtype.ext e.inv_hom_id }

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory
open CategoryTheory TensorRealization
variable {k : Type u} [CommRing k] {P Q : Presentation k} {K : Signature.{u}}

/-- A vocabulary naming actual primitive arguments of a full-domain theory has no relation or partial slots. -/
def namesSignatureFullDomain (names : SignatureNames K P.signature) : FullDomainTensorSignature K where
  noRelations := ⟨fun r => P.fullDomain.noRelations.elim (names.onRel r)⟩
  noPartial := ⟨fun p => P.fullDomain.noPartial.elim (names.onPartial p)⟩

/-- The observation vocabulary carries no new Law obligations. -/
def namesPrimitiveTheory (names : SignatureNames K P.signature) : Presentation k where
  signature := K
  fullDomain := namesSignatureFullDomain names
  LawName := PEmpty
  law l := nomatch l

/-- Interpret a vocabulary in the original named primitives, allowing names to coincide. -/
def namesInterpretation (sourceNames : SignatureNames K P.signature)
    (targetNames : SignatureNames K Q.signature) : Interpretation (namesPrimitiveTheory sourceNames) Q where
  toSubstitution := Substitution.ofNames targetNames
  lawProof l := nomatch l

/-- Read the original runtime primitives at the named sorts and positions. -/
def namesReduct (names : SignatureNames K P.signature) (R : CommAlgCat.{u} k) :
    Models P R ⥤ TensorStructure R K :=
  (modelsProperty P R).ι ⋙ pullback (Substitution.ofNames (k := R) names)

/-- Forgetting the internally empty-Law model after native named pullback is precisely the original whole named reduct. -/
theorem namesInterpretation_reduct (sourceNames : SignatureNames K P.signature)
    (targetNames : SignatureNames K Q.signature) (R : CommAlgCat.{u} k) :
    modelPullback (namesInterpretation sourceNames targetNames) R ⋙
      (modelsProperty (namesPrimitiveTheory sourceNames) R).ι =
      namesReduct (P := Q) targetNames R := by
  change (modelsProperty Q R).ι ⋙
    pullback ((Substitution.ofNames (k := k) targetNames).mapScalars (algebraMap k R)) =
      (modelsProperty Q R).ι ⋙ pullback (Substitution.ofNames (k := R) targetNames)
  rw [mapScalars_names]

/-- Original program derivations identify the simultaneous named reducts of the actual models. -/
theorem namesWitnessPullbackSquare (i : Interpretation P Q)
    (sourceNames : SignatureNames K P.signature) (targetNames : SignatureNames K Q.signature)
    (kept : ComparisonWitness (i.comp (namesInterpretation sourceNames sourceNames))
      (namesInterpretation sourceNames targetNames)) (R : CommAlgCat.{u} k) :
    modelPullback i R ⋙ namesReduct (P := P) sourceNames R = namesReduct (P := Q) targetNames R := by
  rw [← namesInterpretation_reduct sourceNames sourceNames R, ← Functor.assoc,
    modelPullback_comp]
  rw [modelPullback_eq _ _ ⟨kept⟩ R]
  exact namesInterpretation_reduct sourceNames targetNames R

/-- The original fixed vocabulary viewed as a full-domain tensor signature. -/
def sharedSignatureFullDomain (names : Subsignature K P.signature) : FullDomainTensorSignature K :=
  namesSignatureFullDomain names.val

/-- The original fixed primitive vocabulary with no additional written Laws. -/
def sharedPrimitiveTheory (names : Subsignature K P.signature) : Presentation k :=
  namesPrimitiveTheory names.val

/-- Named inclusion of the original injective shared vocabulary. -/
def sharedNameInterpretation (sourceNames : Subsignature K P.signature)
    (targetNames : Subsignature K Q.signature) : Interpretation (sharedPrimitiveTheory sourceNames) Q :=
  namesInterpretation sourceNames.val targetNames.val

/-- The original fixed reduct is the named pullback of the original shared vocabulary. -/
theorem sharedNameInterpretation_reduct (sourceNames : Subsignature K P.signature)
    (targetNames : Subsignature K Q.signature) (R : CommAlgCat.{u} k) :
    modelPullback (sharedNameInterpretation sourceNames targetNames) R ⋙
      (modelsProperty (sharedPrimitiveTheory sourceNames) R).ι =
      fixedReduct (P := Q) targetNames R :=
  namesInterpretation_reduct sourceNames.val targetNames.val R

/-- Original derivation trees fixing each shared primitive generate the whole native fixed-reduct square. -/
theorem fixedWitnessPullbackSquare (i : Interpretation P Q)
    (sourceNames : Subsignature K P.signature) (targetNames : Subsignature K Q.signature)
    (kept : ComparisonWitness (i.comp (sharedNameInterpretation sourceNames sourceNames))
      (sharedNameInterpretation sourceNames targetNames)) (R : CommAlgCat.{u} k) :
    modelPullback i R ⋙ fixedReduct (P := P) sourceNames R = fixedReduct (P := Q) targetNames R :=
  namesWitnessPullbackSquare i sourceNames.val targetNames.val kept R

end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TensorTheory
open CategoryTheory Opposite TensorRealization
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]

section VariableTheory
variable (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (R : CommAlgCat.{u} k)

/-- Original shared program comparisons generate the whole native reduct transformation on every theory index. -/
def fixedReductTransformation : mixedModels E R ⟶
    (Functor.const Jᵒᵖ).obj (Cat.of (TensorStructure R K)) where
  app X := (fixedReduct (P := E.obj X.unop) (names X.unop) R).toCatHom
  naturality {X Y} f := by
    apply Cat.ext
    change nativeModelPullback (E.map f.unop) R ⋙ fixedReduct (names Y.unop) R =
      fixedReduct (names X.unop) R ⋙ 𝟭 _
    rw [Functor.comp_id, ← rep_eq f.unop]
    exact fixedWitnessPullbackSquare (rep f.unop) (names Y.unop) (names X.unop) (kept f.unop) R

/-- The actual all-theory total category maps to the original whole shared native structure. -/
def fixedTotalReduct : TotalCategory (mixedSemantics E R) ⥤ TensorStructure R K :=
  NativeFixedReduct.ordinaryTotalReduct (mixedModels E R) (TensorStructure R K)
    (fixedReductTransformation E names rep rep_eq kept R)

/-- Every actual total object retains its original entire named primitive reduct. -/
theorem fixedTotalReduct_obj (A : TotalCategory (mixedSemantics E R)) :
    (fixedTotalReduct E names rep rep_eq kept R).obj A =
      (fixedReduct (P := E.obj A.base) (names A.base) R).obj A.fiber := rfl

/-- All actual total objects and all maps fixing arbitrary original shared data form the existing categorical fiber. -/
abbrev FixedTotal (data : TensorStructure R K) := (fixedTotalReduct E names rep rep_eq kept R).Fiber data

/-- Every independently supplied fixed native model is retained as a whole total fiber object. -/
def fixedTotalObject (data : TensorStructure R K) (i : J)
    (A : FixedModels (P := E.obj i) (names i) R data) : FixedTotal E names rep rep_eq kept R data :=
  ⟨⟨i,A.val⟩,A.property⟩

/-- Every independent original theory index and whole fixed native model is exactly one actual total fiber object. -/
def fixedTotalObjectEquiv (data : TensorStructure R K) :
    (Σ i : J, FixedModels (P := E.obj i) (names i) R data) ≃ FixedTotal E names rep rep_eq kept R data where
  toFun A := fixedTotalObject E names rep rep_eq kept R data A.1 A.2
  invFun A := ⟨A.val.base, ⟨A.val.fiber, A.property⟩⟩
  left_inv A := by rcases A with ⟨i,A,h⟩; rfl
  right_inv A := by rcases A with ⟨⟨i,A⟩,h⟩; rfl

/-- Read a native vertical map through the actual variable-theory total action, cancelling its original unit. -/
theorem fixedTotalReduct_vertical (i : J) {A B : Models (E.obj i) R} (H : A ⟶ B) :
    (fixedTotalReduct E names rep rep_eq kept R).map
      (NativeFixedReduct.verticalArrow (mixedModels E R) i H) =
      (fixedReduct (P := E.obj i) (names i) R).map H :=
  NativeFixedReduct.ordinaryTotalReduct_vertical (mixedModels E R) (TensorStructure R K)
    (fixedReductTransformation E names rep rep_eq kept R) i H

/-- Original fixed native maps enter the all-theory total fiber without any new fixedness certificate. -/
def fixedTotalVertical (data : TensorStructure R K) (i : J)
    {A B : FixedModels (P := E.obj i) (names i) R data} (H : A ⟶ B) :
    fixedTotalObject E names rep rep_eq kept R data i A ⟶ fixedTotalObject E names rep rep_eq kept R data i B :=
  ⟨NativeFixedReduct.verticalArrow (mixedModels E R) i H.val,
    (NativeFixedReduct.fixes_iff (fixedTotalReduct E names rep rep_eq kept R)
      (fixedTotalObject E names rep rep_eq kept R data i A) (fixedTotalObject E names rep rep_eq kept R data i B)
      (NativeFixedReduct.verticalArrow (mixedModels E R) i H.val)).1 (by
      dsimp only [NativeFixedReduct.Fixes]
      rw [fixedTotalReduct_vertical]
      exact (NativeFixedReduct.fixes_iff (fixedReduct (names i) R) A B H.val).2 H.property)⟩

/-- Reading a whole actual vertical arrow reflects the original fixed native H condition before any concrete theory is expanded. -/
theorem fixedTotalVertical_reflect (data : TensorStructure R K) (i : J)
    {A B : FixedModels (P := E.obj i) (names i) R data}
    (H : fixedTotalObject E names rep rep_eq kept R data i A ⟶
      fixedTotalObject E names rep rep_eq kept R data i B)
    (h : A.val ⟶ B.val)
    (equal : H.val = NativeFixedReduct.verticalArrow (mixedModels E R) i h) :
    NativeFixedReduct.Fixes (fixedReduct (P := E.obj i) (names i) R) A B h := by
  have fixed := (NativeFixedReduct.fixes_iff (fixedTotalReduct E names rep rep_eq kept R)
    (fixedTotalObject E names rep rep_eq kept R data i A)
    (fixedTotalObject E names rep rep_eq kept R data i B) H.val).2 H.property
  dsimp only [NativeFixedReduct.Fixes] at fixed ⊢
  rw [equal, fixedTotalReduct_vertical] at fixed
  exact fixed

/-- Independent original index, linear primitive H and the whole shared-identity equation before fiber packaging. -/
def FixedRawHom (data : TensorStructure R K) (A B : FixedTotal E names rep rep_eq kept R data) :=
  Σ f : A.val.base ⟶ B.val.base,
    {H : IndexedPrimitiveMap E R f A.val.fiber B.val.fiber //
      NativeFixedReduct.Fixes (fixedTotalReduct E names rep rep_eq kept R) A B ⟨f,H.toModelHom⟩}

/-- Every raw fixed H is exactly one actual fixed total map, in both directions. -/
def fixedRawHomEquiv (data : TensorStructure R K) (A B : FixedTotal E names rep rep_eq kept R data) :
    FixedRawHom E names rep rep_eq kept R data A B ≃ (A ⟶ B) where
  toFun H := ⟨⟨H.1,H.2.val.toModelHom⟩,
    (NativeFixedReduct.fixes_iff (fixedTotalReduct E names rep rep_eq kept R) A B _).1 H.2.property⟩
  invFun H := ⟨H.val.base, ⟨IndexedPrimitiveMap.ofModelHom H.val.fiber, by
    simpa only [IndexedPrimitiveMap.toModelHom_ofModelHom] using
      (NativeFixedReduct.fixes_iff (fixedTotalReduct E names rep rep_eq kept R) A B H.val).2 H.property⟩⟩
  left_inv H := by
    rcases H with ⟨f,H,hfix⟩
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Subtype.ext
    exact IndexedPrimitiveMap.ofModelHom_toModelHom H
  right_inv H := by
    apply Subtype.ext
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
    simp only [IndexedPrimitiveMap.toModelHom_ofModelHom, eqToHom_refl, Category.comp_id]

/-- The full original raw linear family is retained by the actual fixed total map. -/
theorem fixedRawHomEquiv_native (data : TensorStructure R K)
    (A B : FixedTotal E names rep rep_eq kept R data) (H : FixedRawHom E names rep rep_eq kept R data A B) :
    ((fixedRawHomEquiv E names rep rep_eq kept R data A B) H).val.fiber.hom.onSort = H.2.val.val := rfl

end VariableTheory
end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TensorTheory.Specified
open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k]

namespace RawShared

/-- 元のsort/total/quantityとarityを保持する、空relation/partialのtotal語彙。 -/
def totalSignature (K : Signature.{u}) : Signature.{u} where
  SortType := K.SortType
  Total := K.Total
  Quantity := K.Quantity
  Rel := PEmpty
  Partial := PEmpty
  totalArity := K.totalArity
  quantityArity := K.quantityArity
  relInputs r := nomatch r
  partialArity p := nomatch p

/-- 元の全primitiveとそのarityを保持する空Law presentation。 -/
def presentation (K : Signature.{u}) : Presentation k where
  totalTheory := {
    signature := totalSignature K
    fullDomain := ⟨⟨PEmpty.elim⟩, ⟨PEmpty.elim⟩⟩
    LawName := PEmpty
    law := PEmpty.elim }
  Rel := K.Rel
  Partial := K.Partial
  relInputs := K.relInputs
  partialArity := K.partialArity

omit [CommRing k] in
/-- 定義上、全relation/domain/value vocabularyは元のKそのもの。 -/
theorem signature_eq (K : Signature.{u}) : (presentation (k := k) K).signature = K := by
  cases K
  rfl

variable {K : Signature.{u}} {P Q : Presentation k}

/-- The total vocabulary of a name map, allowing named sorts to coincide. -/
def namesTotal (n : SignatureNames K P.signature) :
    SignatureNames (totalSignature K) P.totalTheory.signature where
  onSort := n.onSort
  onTotal := n.onTotal
  onQuantity := n.onQuantity
  onRel := PEmpty.elim
  onPartial := PEmpty.elim
  totalArity := n.totalArity
  quantityArity := n.quantityArity
  relInputs r := nomatch r
  partialArity p := nomatch p

/-- Read actual named primitives, allowing the same ambient sort at several observation sorts. -/
def namesInterpretation (n : SignatureNames K P.signature) :
    Interpretation (presentation (k := k) K) P where
  program := {
    toSubstitution := Substitution.ofNames (namesTotal n)
    lawProof l := nomatch l }
  relation := n.onRel
  partialOp := n.onPartial
  relationInputs r := by
    change (K.relInputs r).map n.onSort = P.relInputs (n.onRel r)
    exact n.relInputs r
  partialInputs p := by
    change (K.partialArity p).inputs.map n.onSort = (P.partialArity (n.onPartial p)).inputs
    exact congrArg Arity.inputs (n.partialArity p)
  partialOutput p := by
    change n.onSort (K.partialArity p).output = (P.partialArity (n.onPartial p)).output
    exact congrArg Arity.output (n.partialArity p)

/-- The two total-vocabulary name maps produce the original primitive names. -/
theorem namesInterpretation_substitution (n : SignatureNames K P.signature) :
    (namesInterpretation n).substitution.toSubstitution = Substitution.ofNames (k := k) n := by
  apply subst_ext_pointwise (i := (namesInterpretation n).substitution.toSubstitution)
    (j := Substitution.ofNames (k := k) n) rfl
  · intro f
    have translated : HEq ((namesInterpretation n).substitution.total f)
        (((Substitution.ofNames (k := k) (namesTotal n)).total f).rename P.names) := by
      simp only [Interpretation.substitution, namesInterpretation, eq_mp_eq_cast, cast_heq_iff_heq]
      rfl
    have composition := substitution_comp_total_heq
      (Substitution.ofNames (k := k) (namesTotal n)) (Substitution.ofNames P.names) f
    rw [Substitution.ofNames_expression] at composition
    refine translated.trans (composition.symm.trans
      ((comp_names_inner_total (Substitution.ofNames (k := k) P.names) (namesTotal n) f).trans ?_))
    have left : HEq ((Substitution.ofNames (k := k) P.names).total ((namesTotal n).onTotal f))
        (TensorExpression.total (R := k) (sig := P.signature) (n.onTotal f)) := by
      simp only [Substitution.ofNames, TensorExpression.rename, cast_heq_iff_heq]
      rfl
    have right : HEq ((Substitution.ofNames (k := k) n).total f)
        (TensorExpression.total (R := k) (sig := P.signature) (n.onTotal f)) := by
      simp only [Substitution.ofNames, TensorExpression.rename, cast_heq_iff_heq]
      rfl
    exact left.trans right.symm
  · intro q
    have translated : HEq ((namesInterpretation n).substitution.quantity q)
        (((Substitution.ofNames (k := k) (namesTotal n)).quantity q).rename P.names) := by
      simp only [Interpretation.substitution, namesInterpretation, eq_mp_eq_cast, cast_heq_iff_heq]
      rfl
    have composition := substitution_comp_quantity_heq
      (Substitution.ofNames (k := k) (namesTotal n)) (Substitution.ofNames P.names) q
    rw [Substitution.ofNames_expression] at composition
    refine translated.trans (composition.symm.trans
      ((comp_names_inner_quantity (Substitution.ofNames (k := k) P.names) (namesTotal n) q).trans ?_))
    have left : HEq ((Substitution.ofNames (k := k) P.names).quantity ((namesTotal n).onQuantity q))
        (TensorExpression.quantity (R := k) (sig := P.signature) (n.onQuantity q)) := by
      simp only [Substitution.ofNames, TensorExpression.rename, cast_heq_iff_heq]
      rfl
    have right : HEq ((Substitution.ofNames (k := k) n).quantity q)
        (TensorExpression.quantity (R := k) (sig := P.signature) (n.onQuantity q)) := by
      simp only [Substitution.ofNames, TensorExpression.rename, cast_heq_iff_heq]
      rfl
    exact left.trans right.symm

/-- The total vocabulary of the original fixed inclusion. -/
def totalNames (n : Subsignature K P.signature) :
    SignatureNames (totalSignature K) P.totalTheory.signature := namesTotal n.val

/-- The original fixed inclusion as the special case of an injective name map. -/
def inclusion (n : Subsignature K P.signature) :
    Interpretation (presentation (k := k) K) P := namesInterpretation n.val

/-- The original fixed inclusion retains exactly the original primitive substitution. -/
theorem inclusion_substitution (n : Subsignature K P.signature) :
    (inclusion n).substitution.toSubstitution = Substitution.ofNames (k := k) n.val :=
  namesInterpretation_substitution n.val

/-- SpecifiedDomainSubstitutionのarity欄はproofなので3つのdata欄で決まる。
The proof fields do not change the original primitive substitution data. -/
private theorem specifiedSubstitution_ext {R : Type u} {S T : Signature.{u}}
    {a b : SpecifiedDomainSubstitution R S T}
    (h : a.toSubstitution = b.toSubstitution)
    (hr : a.relation = b.relation) (hp : a.partialOp = b.partialOp) : a = b := by
  cases a
  cases b
  cases h
  cases hr
  cases hp
  rfl

/-- The named substitution reads the actual total, relation and partial-operation names. -/
def namesSubstitution (n : SignatureNames K P.signature) (R : Type u) :
    SpecifiedDomainSubstitution R K P.signature where
  toSubstitution := Substitution.ofNames n
  relation := n.onRel
  partialOp := n.onPartial
  relationInputs := n.relInputs
  partialInputs p := congrArg Arity.inputs (n.partialArity p)
  partialOutput p := congrArg Arity.output (n.partialArity p)

/-- Extending the coefficients of a name interpretation gives the original named substitution. -/
theorem namesInterpretation_scalarSubstitution (n : SignatureNames K P.signature)
    (R : CommAlgCat.{u} k) :
    (namesInterpretation n).substitution.mapScalars (algebraMap k R) = namesSubstitution n R := by
  apply specifiedSubstitution_ext
  · change ((namesInterpretation n).substitution.toSubstitution).mapScalars (algebraMap k R) =
      Substitution.ofNames n
    rw [namesInterpretation_substitution, mapScalars_names]
  · rfl
  · rfl

/-- 係数を変えた包含は既存のnative named substitutionそのもの。 -/
theorem inclusion_scalarSubstitution (n : Subsignature K P.signature) (R : CommAlgCat.{u} k) :
    (inclusion n).substitution.mapScalars (algebraMap k R) = fixedNamesSubstitution n R :=
  namesInterpretation_scalarSubstitution n.val R

/-- 空Lawモデル性を忘れると元の任意の共有native diagramへ戻る。 -/
def forget (K : Signature.{u}) (R : CommAlgCat.{u} k) :
    Models (presentation (k := k) K) R ⥤ TensorDomainStructure.Diagrams R K :=
  (modelProperty (presentation K) R).ι

/-- Read the original diagram primitives at their named sorts and positions. -/
def namesReduct (n : SignatureNames K P.signature) (R : CommAlgCat.{u} k) :
    Models P R ⥤ TensorDomainStructure.Diagrams R K :=
  (modelProperty P R).ι ⋙ domainPullback (namesSubstitution n R)

/-- The original named diagram reduct is obtained by forgetting the lawless model. -/
theorem namesInterpretation_forget (n : SignatureNames K P.signature) (R : CommAlgCat.{u} k) :
    pullback (namesInterpretation n) R ⋙ forget K R = namesReduct (P := P) n R := by
  change (modelProperty P R).ι ⋙
      domainPullback ((namesInterpretation n).substitution.mapScalars (algebraMap k R)) =
    (modelProperty P R).ι ⋙ domainPullback (namesSubstitution n R)
  rw [namesInterpretation_scalarSubstitution]

/-- A program derivation and the original relation and partial names determine the native named diagram square. -/
theorem namesPullbackSquare (i : Interpretation P Q)
    (sourceNames : SignatureNames K P.signature) (targetNames : SignatureNames K Q.signature)
    (program : TensorTheory.ComparisonWitness
      (i.comp (namesInterpretation sourceNames)).program (namesInterpretation targetNames).program)
    (relations : ∀ r, i.relation (sourceNames.onRel r) = targetNames.onRel r)
    (partials : ∀ p, i.partialOp (sourceNames.onPartial p) = targetNames.onPartial p)
    (R : CommAlgCat.{u} k) :
    pullback i R ⋙ namesReduct (P := P) sourceNames R = namesReduct (P := Q) targetNames R := by
  have comparison : (i.comp (namesInterpretation sourceNames)).arrow = (namesInterpretation targetNames).arrow :=
    Quotient.sound ⟨⟨program⟩, (by
      funext r
      change i.relation (sourceNames.onRel r) = targetNames.onRel r
      exact relations r), (by
      funext p
      change i.partialOp (sourceNames.onPartial p) = targetNames.onPartial p
      exact partials p)⟩
  calc
    _ = (pullback i R ⋙ pullback (namesInterpretation sourceNames) R) ⋙ forget K R := by
      rw [Functor.assoc, namesInterpretation_forget]
    _ = pullback (i.comp (namesInterpretation sourceNames)) R ⋙ forget K R := by
      rw [theory_composition]
    _ = pullback (namesInterpretation targetNames) R ⋙ forget K R := by
      rw [pullback_of_arrow_eq _ _ comparison R]
    _ = _ := namesInterpretation_forget targetNames R

/-- Named pullback followed by forgetful evaluation equals the original fixed reduct. -/
theorem inclusion_forget (n : Subsignature K P.signature) (R : CommAlgCat.{u} k) :
    pullback (inclusion n) R ⋙ forget K R = fixedReduct (P := P) n R :=
  namesInterpretation_forget n.val R

/-- The original injective shared-primitive square. -/
theorem fixedPullbackSquare (i : Interpretation P Q)
    (sourceNames : Subsignature K P.signature) (targetNames : Subsignature K Q.signature)
    (program : TensorTheory.ComparisonWitness
      (i.comp (inclusion sourceNames)).program (inclusion targetNames).program)
    (relations : ∀ r, i.relation (sourceNames.val.onRel r) = targetNames.val.onRel r)
    (partials : ∀ p, i.partialOp (sourceNames.val.onPartial p) = targetNames.val.onPartial p)
    (R : CommAlgCat.{u} k) :
    pullback i R ⋙ fixedReduct (P := P) sourceNames R = fixedReduct (P := Q) targetNames R :=
  namesPullbackSquare i sourceNames.val targetNames.val program relations partials R

/-- 任意の元の全diagram Dに対し、元のfixed fiber全体のnative pullbackを得る。 -/
def fixedPullback (i : Interpretation P Q)
    (sourceNames : Subsignature K P.signature) (targetNames : Subsignature K Q.signature)
    (program : TensorTheory.ComparisonWitness
      (i.comp (inclusion sourceNames)).program (inclusion targetNames).program)
    (relations : ∀ r, i.relation (sourceNames.val.onRel r) = targetNames.val.onRel r)
    (partials : ∀ p, i.partialOp (sourceNames.val.onPartial p) = targetNames.val.onPartial p)
    (R : CommAlgCat.{u} k) (D : TensorDomainStructure.Diagrams R K) :
    FixedModels (P := Q) targetNames R D ⥤ FixedModels (P := P) sourceNames R D :=
  NativeFixedReduct.transport (fixedReduct (P := Q) targetNames R)
    (fixedReduct (P := P) sourceNames R) (pullback i R) (𝟭 _)
    (by simpa only [Functor.comp_id] using
      (fixedPullbackSquare i sourceNames targetNames program relations partials R).symm) D

end RawShared
end SHIGURE.SemanticChanges.TensorTheory.Specified

namespace SHIGURE.SemanticChanges.TensorTheory.Specified
open CategoryTheory Opposite TensorRealization
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]

section VariableTheory
variable (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k)

/-- Original shared program comparisons generate the whole native reduct transformation on every theory index. -/
def fixedReductTransformation : mixedModels E R ⟶
    (Functor.const Jᵒᵖ).obj (Cat.of (TensorDomainStructure.Diagrams R K)) where
  app X := (fixedReduct (P := E.obj X.unop) (names X.unop) R).toCatHom
  naturality {X Y} f := by
    apply Cat.ext
    change ((nativeModels R).map (E.map f.unop).op).toFunctor ⋙ fixedReduct (names Y.unop) R =
      fixedReduct (names X.unop) R ⋙ 𝟭 _
    rw [Functor.comp_id, ← rep_eq f.unop]
    exact RawShared.fixedPullbackSquare (rep f.unop) (names Y.unop) (names X.unop)
      (kept f.unop) (keptRelations f.unop) (keptPartials f.unop) R

/-- The actual all-theory total category maps to the original whole shared native structure. -/
def fixedTotalReduct : TotalCategory (mixedSemantics E R) ⥤ TensorDomainStructure.Diagrams R K :=
  NativeFixedReduct.ordinaryTotalReduct (mixedModels E R) (TensorDomainStructure.Diagrams R K)
    (fixedReductTransformation E names rep rep_eq kept keptRelations keptPartials R)

/-- Every actual total object retains its original entire named primitive reduct. -/
theorem fixedTotalReduct_obj (A : TotalCategory (mixedSemantics E R)) :
    (fixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R).obj A =
      (fixedReduct (P := E.obj A.base) (names A.base) R).obj A.fiber := rfl

/-- All actual total objects and all maps fixing arbitrary original shared data form the existing categorical fiber. -/
abbrev FixedTotal (data : TensorDomainStructure.Diagrams R K) := (fixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R).Fiber data

/-- Every independently supplied fixed native model is retained as a whole total fiber object. -/
def fixedTotalObject (data : TensorDomainStructure.Diagrams R K) (i : J)
    (A : FixedModels (P := E.obj i) (names i) R data) : FixedTotal E names rep rep_eq kept keptRelations keptPartials R data :=
  ⟨⟨i,A.val⟩,A.property⟩

/-- Every independent original theory index and whole fixed native model is exactly one actual total fiber object. -/
def fixedTotalObjectEquiv (data : TensorDomainStructure.Diagrams R K) :
    (Σ i : J, FixedModels (P := E.obj i) (names i) R data) ≃ FixedTotal E names rep rep_eq kept keptRelations keptPartials R data where
  toFun A := fixedTotalObject E names rep rep_eq kept keptRelations keptPartials R data A.1 A.2
  invFun A := ⟨A.val.base, ⟨A.val.fiber, A.property⟩⟩
  left_inv A := by rcases A with ⟨i,A,h⟩; rfl
  right_inv A := by rcases A with ⟨⟨i,A⟩,h⟩; rfl

/-- Read a native vertical map through the actual variable-theory total action, cancelling its original unit. -/
theorem fixedTotalReduct_vertical (i : J) {A B : Models (E.obj i) R} (H : A ⟶ B) :
    (fixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R).map
      (NativeFixedReduct.verticalArrow (mixedModels E R) i H) =
      (fixedReduct (P := E.obj i) (names i) R).map H :=
  NativeFixedReduct.ordinaryTotalReduct_vertical (mixedModels E R) (TensorDomainStructure.Diagrams R K)
    (fixedReductTransformation E names rep rep_eq kept keptRelations keptPartials R) i H

/-- Original fixed native maps enter the all-theory total fiber without any new fixedness certificate. -/
def fixedTotalVertical (data : TensorDomainStructure.Diagrams R K) (i : J)
    {A B : FixedModels (P := E.obj i) (names i) R data} (H : A ⟶ B) :
    fixedTotalObject E names rep rep_eq kept keptRelations keptPartials R data i A ⟶ fixedTotalObject E names rep rep_eq kept keptRelations keptPartials R data i B :=
  ⟨NativeFixedReduct.verticalArrow (mixedModels E R) i H.val,
    (NativeFixedReduct.fixes_iff (fixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R)
      (fixedTotalObject E names rep rep_eq kept keptRelations keptPartials R data i A) (fixedTotalObject E names rep rep_eq kept keptRelations keptPartials R data i B)
      (NativeFixedReduct.verticalArrow (mixedModels E R) i H.val)).1 (by
      dsimp only [NativeFixedReduct.Fixes]
      rw [fixedTotalReduct_vertical]
      exact (NativeFixedReduct.fixes_iff (fixedReduct (names i) R) A B H.val).2 H.property)⟩

/-- Independent original index, linear primitive H and the whole shared-identity equation before fiber packaging. -/
def FixedRawHom (data : TensorDomainStructure.Diagrams R K) (A B : FixedTotal E names rep rep_eq kept keptRelations keptPartials R data) :=
  Σ f : A.val.base ⟶ B.val.base,
    {H : IndexedPrimitiveMap E R f A.val.fiber B.val.fiber //
      NativeFixedReduct.Fixes (fixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R) A B ⟨f,H.toModelHom⟩}

/-- Every raw fixed H is exactly one actual fixed total map, in both directions. -/
def fixedRawHomEquiv (data : TensorDomainStructure.Diagrams R K) (A B : FixedTotal E names rep rep_eq kept keptRelations keptPartials R data) :
    FixedRawHom E names rep rep_eq kept keptRelations keptPartials R data A B ≃ (A ⟶ B) where
  toFun H := ⟨⟨H.1,H.2.val.toModelHom⟩,
    (NativeFixedReduct.fixes_iff (fixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R) A B _).1 H.2.property⟩
  invFun H := ⟨H.val.base, ⟨IndexedPrimitiveMap.ofModelHom H.val.fiber, by
    simpa only [IndexedPrimitiveMap.toModelHom_ofModelHom] using
      (NativeFixedReduct.fixes_iff (fixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R) A B H.val).2 H.property⟩⟩
  left_inv H := by
    rcases H with ⟨f,H,hfix⟩
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Subtype.ext
    exact IndexedPrimitiveMap.ofModelHom_toModelHom H
  right_inv H := by
    apply Subtype.ext
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
    simp only [IndexedPrimitiveMap.toModelHom_ofModelHom, eqToHom_refl, Category.comp_id]

/-- The whole original linear/submodule primitive record is recovered from every generated actual fixed total map. -/
theorem fixedRawHomEquiv_original (data : TensorDomainStructure.Diagrams R K)
    (A B : FixedTotal E names rep rep_eq kept keptRelations keptPartials R data)
    (H : FixedRawHom E names rep rep_eq kept keptRelations keptPartials R data A B) :
    IndexedPrimitiveMap.ofModelHom
      (((fixedRawHomEquiv E names rep rep_eq kept keptRelations keptPartials R data A B) H).val.fiber) =
      H.2.val := IndexedPrimitiveMap.ofModelHom_toModelHom H.2.val

end VariableTheory
end SHIGURE.SemanticChanges.TensorTheory.Specified

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory

section AllFixedComparisons
variable {B : Type j} [Category.{h} B] {F : TheorySemantics.{j,h,u,v} B}
  {D : Type*} [Category D] (p : TotalCategory F ⥤ D) (d : D)

/-- Independent original theory/state endpoint comparisons with the shared identity on each whole original reduct. -/
abbrev FixedTotalComparison (X Y : Arrow (p.Fiber d)) :=
  {c : TotalComparison F X.hom.val Y.hom.val //
    Fixes p X.left Y.left c.toArrowIso.hom.left ∧ Fixes p X.right Y.right c.toArrowIso.hom.right}

/-- The original shared endpoint equations lift the whole independent comparison and its inverse to the actual fixed fiber. -/
def fixedComparisonToArrowIso {X Y : Arrow (p.Fiber d)} (c : FixedTotalComparison p d X Y) : X ≅ Y :=
  Arrow.isoMk (fiberIso p (Comma.leftIso c.val.toArrowIso) c.property.1)
    (fiberIso p (Comma.rightIso c.val.toArrowIso) c.property.2) (by
      apply Subtype.ext
      exact c.val.toArrowIso.hom.w)

/-- The actual fixed comparison reads exactly the existing whole ambient total comparison. -/
theorem fixedComparisonToArrowIso_forget {X Y : Arrow (p.Fiber d)}
    (c : FixedTotalComparison p d X Y) :
    (Functor.Fiber.fiberInclusion (p := p) (S := d)).mapArrow.mapIso
      (fixedComparisonToArrowIso p d c) = c.val.toArrowIso := by
  apply Iso.ext
  apply Arrow.hom_ext <;> rfl

/-- Every fixed native comparison supplies its independent original α/β/state/q/κ data and both shared endpoint identities. -/
def fixedComparisonOfArrowIso {X Y : Arrow (p.Fiber d)} (e : X ≅ Y) : FixedTotalComparison p d X Y := by
  let e' := (Functor.Fiber.fiberInclusion (p := p) (S := d)).mapArrow.mapIso e
  refine ⟨TotalComparison.ofArrowIso e', ?_, ?_⟩
  · change Fixes p X.left Y.left (TotalComparison.ofArrowIso e').toArrowIso.hom.left
    rw [TotalComparison.toArrowIso_ofArrowIso]
    exact (fixes_iff p X.left Y.left e.hom.left.val).2 e.hom.left.property
  · change Fixes p X.right Y.right (TotalComparison.ofArrowIso e').toArrowIso.hom.right
    rw [TotalComparison.toArrowIso_ofArrowIso]
    exact (fixes_iff p X.right Y.right e.hom.right.val).2 e.hom.right.property

/-- All independent original fixed total comparisons correspond to all actual fixed change comparisons, in both directions. -/
def fixedTotalComparisonEquiv (X Y : Arrow (p.Fiber d)) : FixedTotalComparison p d X Y ≃ (X ≅ Y) where
  toFun := fixedComparisonToArrowIso p d
  invFun := fixedComparisonOfArrowIso p d
  left_inv c := by
    apply Subtype.ext
    change TotalComparison.ofArrowIso
      ((Functor.Fiber.fiberInclusion (p := p) (S := d)).mapArrow.mapIso
        (fixedComparisonToArrowIso p d c)) = c.val
    rw [fixedComparisonToArrowIso_forget, TotalComparison.ofArrowIso_toArrowIso]
  right_inv e := by
    have ambient : (Functor.Fiber.fiberInclusion (p := p) (S := d)).mapArrow.mapIso
        (fixedComparisonToArrowIso p d (fixedComparisonOfArrowIso p d e)) =
        (Functor.Fiber.fiberInclusion (p := p) (S := d)).mapArrow.mapIso e := by
      rw [fixedComparisonToArrowIso_forget]
      exact TotalComparison.toArrowIso_ofArrowIso _
    apply Iso.ext
    apply Arrow.hom_ext
    · apply Subtype.ext
      exact congrArg (fun f => f.hom.left) ambient
    · apply Subtype.ext
      exact congrArg (fun f => f.hom.right) ambient

/-- The same classification retains every comparison in the existing change groupoid. -/
def fixedChangeHomEquiv (X Y : ChangeGroupoid (p.Fiber d)) :
    FixedTotalComparison p d X.of Y.of ≃ (X ⟶ Y) where
  toFun c := ⟨fixedComparisonToArrowIso p d c⟩
  invFun c := fixedComparisonOfArrowIso p d c.iso
  left_inv := (fixedTotalComparisonEquiv p d _ _).left_inv
  right_inv c := by
    apply Core.hom_ext
    exact congrArg Iso.hom ((fixedTotalComparisonEquiv p d _ _).right_inv c.iso)

/-- Every original fixed chain comparison yields the full theory/state comparison on each long edge, in every degree. -/
def fixedNerveLongComparison {n : ℕ} {X Y : ChangeNerveGroupoid (p.Fiber d) n}
    (f : X ⟶ Y) (i l : Fin (n + 1)) (hil : i ≤ l) :
    FixedTotalComparison p d (Arrow.mk (changeNerveEdge X i l hil)) (Arrow.mk (changeNerveEdge Y i l hil)) :=
  fixedComparisonOfArrowIso p d
    (Arrow.isoMk (f.iso.app i) (f.iso.app l) (changeNerveEdge_comparison f i l hil).symm)

/-- All fixed native chains retain the existing whole path equivalence, including degree zero. -/
def fixedNervePaths (n : ℕ) : ChangeNerveGroupoid (p.Fiber d) n ≌ ChangeNervePaths (p.Fiber d) n :=
  changeNervePathsEquivalence (p.Fiber d) n

/-- The same fixed native chains retain the original Segal intermediate identification. -/
def fixedNerveSegal (n : ℕ) : ChangeNerveGroupoid (p.Fiber d) (n + 2) ≌ ChangeNervePair (p.Fiber d) n :=
  changeNerveSegalStep (p.Fiber d) n

end AllFixedComparisons
end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
open CategoryTheory TensorRealization NativeGateExamples NativeFixedTotalGate

/-- The actual one-index theory functor, before selecting a native realization. -/
def theories : Index ⥤ Presentation ℤ := (Functor.const Index).obj theory

/-- The original named fixed primitive language at every original theory index. -/
def names (i : Index) : Subsignature fixedSignature (theories.obj i).signature := fixedNames

/-- The original identity program represents every permitted arrow in this minimal theory-index test. -/
def representative {i l : Index} (_f : i ⟶ l) : Interpretation (theories.obj i) (theories.obj l) :=
  Interpretation.identity theory

/-- Each chosen original program is exactly the actual theory functor's quotient arrow. -/
theorem representative_eq {i l : Index} (f : i ⟶ l) : (representative f).arrow = theories.map f := rfl

/-- The raw shared triangle is extracted from the original program quotient's right-unit derivation, without a native square input. -/
def sharedWitness {i l : Index} (f : i ⟶ l) :
    ComparisonWitness ((representative f).comp (sharedNameInterpretation (names i) (names i)))
      (sharedNameInterpretation (names i) (names l)) :=
  Classical.choice (Quotient.exact (show
    (sharedNameInterpretation (names i) (names i)).arrow ≫ (representative f).arrow =
      (sharedNameInterpretation (names i) (names l)).arrow from Category.comp_id _))

/-- The same independently chosen model enters the actual variable-row total fiber. -/
def object : FixedTotal theories names representative representative_eq sharedWitness scalars sharedData :=
  fixedTotalObject theories names representative representative_eq sharedWitness scalars sharedData
    (show Index from Discrete.mk PUnit.unit) (fixedObject scalars)

/-- The original noninvertible H enters the general all-theory fixed total construction. -/
def positive : object ⟶ object :=
  fixedTotalVertical theories names representative representative_eq sharedWitness scalars sharedData
    (show Index from Discrete.mk PUnit.unit) (fixedMap scalars 0 3)

/-- The positive variable-row total arrow is exactly the original native H with the actual theory unit. -/
theorem positive_original : positive.val = NativeFixedReduct.verticalArrow (mixedModels theories scalars)
    (show Index from Discrete.mk PUnit.unit) (fixedMap scalars 0 3).val := rfl

/-- The original ambient doubling map is rejected by the actual all-theory fixed total, not merely its isolated fiber. -/
theorem wrongFixedMap_variable_total_rejected : ¬ ∃ H : object ⟶ object,
    H.val = NativeFixedReduct.verticalArrow (mixedModels theories scalars)
      (show Index from Discrete.mk PUnit.unit) wrongFixedMap := by
  rintro ⟨H, equal⟩
  apply wrongFixedMap_rejected
  exact fixedTotalVertical_reflect theories names representative representative_eq sharedWitness scalars
    sharedData (show Index from Discrete.mk PUnit.unit)
    (A := fixedObject scalars) (B := fixedObject scalars) H wrongFixedMap equal

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory CategoryTheory.Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- StrongTransの2つのdata欄を比較する最小の局所補題。 -/
private theorem strong_trans_data_ext {I : Type j} [Category.{h} I]
    {F G : I ⥤ Cat.{v,u}}
    (α β : F.toPseudoFunctor' ⟶ G.toPseudoFunctor')
    (apps : α.app = β.app)
    (cells : ∀ {X Y : LocallyDiscrete I} (f : X ⟶ Y),
      HEq (α.naturality f) (β.naturality f)) : α = β := by
  cases α with
  | mk a n hn hi hc =>
    cases β with
    | mk a' n' hn' hi' hc' =>
      dsimp only at apps cells
      cases apps
      have naturalities : @n = @n' := by
        funext X Y f
        exact eq_of_heq (cells f)
      cases naturalities
      rfl

universe b hb

/-- The ordinary row map uses the same original components and equality cells
as the assembled coefficient change. -/
theorem ordinary_row_coefficient_change
    {B : Type b} [Category.{hb} B] {I : Type j} [Category.{h} I]
    (D : TheoryRows.{b,hb,j,h,u,v} B I) {R S : B} (f : R ⟶ S) :
    ordinaryChange ({
      app X := (D.coeff X).map f.toLoc
      naturality {_ _} g := D.square f g } : D.row R ⟶ D.row S) = D.change f := by
  let β : D.row R ⟶ D.row S := {
    app X := (D.coeff X).map f.toLoc
    naturality {_ _} g := D.square f g }
  change ordinaryChange β = D.change f
  have apps : (ordinaryChange β).app = (D.change f).app := rfl
  refine strong_trans_data_ext (ordinaryChange β) (D.change f) apps ?_
  intro X Y g
  let square := D.square f g.as
  change HEq (Cat.Hom.isoMk (eqToIso (congrArg Cat.Hom.toFunctor square))) (eqToIso square)
  exact heq_of_eq (ordinary_cell_eq_transport square)

/-- ordinary NatTrans合成のstrict strong transformationは既存の強変換合成そのもの。 -/
theorem ordinary_change_comp {I : Type j} [Category.{h} I]
    {F G H : I ⥤ Cat.{v,u}} (α : F ⟶ G) (β : G ⟶ H) :
    ordinaryChange (α ≫ β) = ordinaryChange α ≫ ordinaryChange β := by
  apply strong_trans_data_ext (ordinaryChange (α ≫ β)) (ordinaryChange α ≫ ordinaryChange β) rfl
  intro X Y f
  apply heq_of_eq
  apply Iso.ext
  simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
  dsimp only [ordinaryChange]
  rw [ordinary_cell_eq_transport ((α ≫ β).naturality f.as),
    ordinary_cell_eq_transport (α.naturality f.as),
    ordinary_cell_eq_transport (β.naturality f.as)]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, eqToHom_trans]

/-- The original total restriction followed by the named reduct is the
total reduct of the composite ordinary row transformation. -/
theorem ordinaryTotalReduct_precompose {I : Type j} [Category.{h} I]
    {F G : Iᵒᵖ ⥤ Cat.{v,u}} {C : Type u} [Category.{v} C]
    (α : F ⟶ G) (β : G ⟶ (Functor.const Iᵒᵖ).obj (Cat.of C)) :
    Pseudofunctor.CoGrothendieck.map (ordinaryChange α) ⋙ ordinaryTotalReduct G C β =
      ordinaryTotalReduct F C (α ≫ β) := by
  simp only [ordinaryTotalReduct, ordinary_change_comp,
    Pseudofunctor.CoGrothendieck.map_comp_eq, Functor.assoc]

/-- 定数native rowのCoGrothendieck係数像を射影すると元のnative functorになる。 -/
private theorem constant_total_projection_square {J : Type j} [Category.{h} J]
    {C D : Type u} [Category.{v} C] [Category.{v} D] (M : C ⥤ D) :
    Pseudofunctor.CoGrothendieck.map
        (ordinaryChange ((Functor.const Jᵒᵖ).map M.toCatHom)) ⋙ constantTotalProjection J D =
      constantTotalProjection J C ⋙ M := by
  refine Functor.hext (fun _ => rfl) ?_
  intro X Y f
  apply heq_of_eq
  change M.map f.fiber ≫
      ((ordinaryChange ((Functor.const Jᵒᵖ).map M.toCatHom)).naturality
        f.base.op.toLoc).hom.toNatTrans.app Y.fiber = M.map f.fiber
  have transportIdentity :
      ((ordinaryChange ((Functor.const Jᵒᵖ).map M.toCatHom)).naturality
        f.base.op.toLoc).hom.toNatTrans.app Y.fiber = 𝟙 (M.obj Y.fiber) := by
    dsimp only [ordinaryChange]
    rw [ordinary_cell_eq_transport (((Functor.const Jᵒᵖ).map M.toCatHom).naturality f.base.op)]
    change (eqToHom (((Functor.const Jᵒᵖ).map M.toCatHom).naturality f.base.op)).toNatTrans.app
      Y.fiber = _
    rw [Cat.eqToHom_app]
    rfl
  rw [transportIdentity]
  exact @Category.comp_id D _ _ _ (M.map f.fiber)

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory
open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]

/-- 全indexの元の共有還元は、実際のtotal native係数拡大と可換する。 -/
theorem fixed_total_coefficient_square
    (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
    (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
    (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
    (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
      ((rep f).comp (sharedNameInterpretation (names i) (names i)))
      (sharedNameInterpretation (names i) (names l)))
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) :
    fixedTotalReduct E names rep rep_eq kept R ⋙ fixedDataChange b =
      mixedTotalCoefficientChange E b ⋙ fixedTotalReduct E names rep rep_eq kept S := by
  let αR := fixedReductTransformation E names rep rep_eq kept R
  let αS := fixedReductTransformation E names rep rep_eq kept S
  let β : mixedModels E R ⟶ mixedModels E S := {
    app X := (coefficientChange (E.obj X.unop) b).toCatHom
    naturality {X Y} f := (tensorRows k).square b (E.op.map f) }
  let γ := (Functor.const Jᵒᵖ).map (fixedDataChange (K := K) b).toCatHom
  have strongβ : NativeFixedReduct.ordinaryChange β = (mixedCoefficientFamily E).map b.toLoc := by
    exact NativeFixedReduct.ordinary_row_coefficient_change ((tensorRows k).reindex E.op) b
  have rowSquare : αR ≫ γ = β ≫ αS := by
    apply NatTrans.ext
    funext X
    apply Cat.ext
    exact fixedCoefficientSquare (P := E.obj X.unop) (names X.unop) b
  change NativeFixedReduct.ordinaryTotalReduct (mixedModels E R) (TensorStructure R K) αR ⋙
      fixedDataChange b =
    Pseudofunctor.CoGrothendieck.map ((mixedCoefficientFamily E).map b.toLoc) ⋙
      NativeFixedReduct.ordinaryTotalReduct (mixedModels E S) (TensorStructure S K) αS
  rw [← strongβ]
  calc
    _ = Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange (αR ≫ γ)) ⋙
        NativeFixedReduct.constantTotalProjection J (TensorStructure S K) := by
      dsimp only [γ]
      simp only [NativeFixedReduct.ordinary_change_comp,
        Pseudofunctor.CoGrothendieck.map_comp_eq, Functor.assoc,
        NativeFixedReduct.constant_total_projection_square,
        NativeFixedReduct.ordinaryTotalReduct]
    _ = Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange (β ≫ αS)) ⋙
        NativeFixedReduct.constantTotalProjection J (TensorStructure S K) := by
      rw [rowSquare]
    _ = Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange β) ⋙
        NativeFixedReduct.ordinaryTotalReduct (mixedModels E S) (TensorStructure S K) αS := by
      simp only [NativeFixedReduct.ordinary_change_comp,
        Pseudofunctor.CoGrothendieck.map_comp_eq, Functor.assoc,
        NativeFixedReduct.ordinaryTotalReduct]

end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TensorTheory.Specified
open CategoryTheory Opposite TensorRealization
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
section VariableTheory
variable (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((rep f).comp (RawShared.inclusion (names i))).program
    (RawShared.inclusion (names l)).program)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k)

/-- Every whole original total model generates its shared admissibility from the native named reduct. -/
def admissibleFixedTotalReduct : TotalCategory (mixedSemantics E R) ⥤ AdmissibleDiagrams R K :=
  (admissibleProperty R K).lift
    (fixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R)
    (fun X => ((admissibleFixedReduct (P := E.obj X.base) (names X.base) R).obj X.fiber).property)

/-- Forgetting this derived property gives the entire original reduct functor, on every theory and H. -/
theorem admissible_fixed_total_reduct_forget :
    admissibleFixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R ⋙
      (admissibleProperty R K).ι =
    fixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R := rfl

/-- An actual model in the original whole fixed fiber proves the shared data's native admissibility. -/
theorem original_fixed_total_admits (data : TensorDomainStructure.Diagrams R K)
    (X : FixedTotal E names rep rep_eq kept keptRelations keptPartials R data) : data.AdmitsBaseChange := by
  have h := ((admissibleFixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R).obj X.val).property
  change (admissibleProperty R K)
    ((fixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R).obj X.val) at h
  rw [X.property] at h
  exact h

/-- The possibly empty original fiber is empty whenever its data lack the property generated by every model. -/
theorem original_fixed_total_isEmpty (data : TensorDomainStructure.Diagrams R K)
    (notAdmissible : ¬ data.AdmitsBaseChange) :
    IsEmpty (FixedTotal E names rep rep_eq kept keptRelations keptPartials R data) :=
  ⟨fun X => notAdmissible (original_fixed_total_admits E names rep rep_eq kept keptRelations keptPartials R data X)⟩

/-- Retaining or forgetting the already derived shared property preserves every original model and H in both directions. -/
def admissibleFixedTotalEquivalence (data : AdmissibleDiagrams R K) :
    (admissibleFixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R).Fiber data ≌
      FixedTotal E names rep rep_eq kept keptRelations keptPartials R data.obj :=
  NativeFixedReduct.propertyFiberEquivalence
    (admissibleFixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R) data
end VariableTheory
end SHIGURE.SemanticChanges.TensorTheory.Specified

namespace SHIGURE.SemanticChanges.TensorTheory
open CategoryTheory Opposite TensorRealization
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
section FixedCoefficients
variable (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : TensorStructure R K)

/-- The native total scalar functor sends every original fixed model and H to the fiber of the actual scalar-image data. -/
def fixedTotalCoefficientChange :
    FixedTotal E names rep rep_eq kept R data ⥤
      FixedTotal E names rep rep_eq kept S ((fixedDataChange b).obj data) :=
  NativeFixedReduct.transport (fixedTotalReduct E names rep rep_eq kept R)
    (fixedTotalReduct E names rep rep_eq kept S) (mixedTotalCoefficientChange E b)
    (fixedDataChange b) (fixed_total_coefficient_square E names rep rep_eq kept b) data

/-- Every independent native model is changed by the original ambient total coefficient functor. -/
theorem fixed_total_coefficient_object (X : FixedTotal E names rep rep_eq kept R data) :
    ((fixedTotalCoefficientChange E names rep rep_eq kept b data).obj X).val =
      (mixedTotalCoefficientChange E b).obj X.val := rfl

/-- Every original native H is changed whole, retaining its original theory arrow and actual interchange. -/
theorem fixed_total_coefficient_map {X Y : FixedTotal E names rep rep_eq kept R data} (H : X ⟶ Y) :
    ((fixedTotalCoefficientChange E names rep rep_eq kept b data).map H).val =
      (mixedTotalCoefficientChange E b).map H.val := rfl

/-- The full changed H reads the original native scalar map followed by the original χ, rather than a new comparison input. -/
theorem fixed_total_coefficient_state {X Y : FixedTotal E names rep rep_eq kept R data} (H : X ⟶ Y) :
    HEq (((fixedTotalCoefficientChange E names rep rep_eq kept b data).map H).val.fiber)
      (@CategoryStruct.comp ((mixedCoefficientFamily E).fiber S X.val.base)
        ((mixedCoefficientFamily E).fiber S X.val.base).str.toCategoryStruct _ _ _
        (((mixedCoefficientFamily E).coefficientChange b X.val.base).map H.val.fiber)
        (((mixedCoefficientFamily E).interchange b H.val.base).hom.app Y.val.fiber)) :=
  mixedTotalCoefficientChange_state E b H.val

/-- The existing change-groupoid functor transports every fixed total change and every endpoint comparison. -/
def fixedTotalCoefficientChanges :
    ChangeGroupoid (FixedTotal E names rep rep_eq kept R data) ⥤
      ChangeGroupoid (FixedTotal E names rep rep_eq kept S ((fixedDataChange b).obj data)) :=
  mapChanges (fixedTotalCoefficientChange E names rep rep_eq kept b data)

/-- All four original endpoint comparison maps are the native scalar images after forgetting only the generated fiber proofs. -/
theorem fixed_total_coefficient_comparison
    {X Y : ChangeGroupoid (FixedTotal E names rep rep_eq kept R data)} (c : X ⟶ Y) :
    ((fixedTotalCoefficientChanges E names rep rep_eq kept b data).map c).iso =
      (fixedTotalCoefficientChange E names rep rep_eq kept b data).mapArrow.mapIso c.iso := rfl

/-- Actual fixed coefficient transport acts on every chain length using the existing nerve functor. -/
def fixedTotalCoefficientNerve (n : ℕ) :
    ChangeNerveGroupoid (FixedTotal E names rep rep_eq kept R data) n ⥤
      ChangeNerveGroupoid (FixedTotal E names rep rep_eq kept S ((fixedDataChange b).obj data)) n :=
  changeNerveMap (fixedTotalCoefficientChange E names rep rep_eq kept b data) n

/-- The actual fixed coefficient functor preserves the full Segal comparison with its original shared intermediate iso. -/
def fixedTotalCoefficientSegal (n : ℕ) :
    fixedTotalCoefficientNerve E names rep rep_eq kept b data (n + 2) ⋙
        (changeNerveSegalStep (FixedTotal E names rep rep_eq kept S ((fixedDataChange b).obj data)) n).functor ≅
      (changeNerveSegalStep (FixedTotal E names rep rep_eq kept R data) n).functor ⋙
        changeNervePairMap (fixedTotalCoefficientChange E names rep rep_eq kept b data) n :=
  changeNerveSegalStep_naturality (fixedTotalCoefficientChange E names rep rep_eq kept b data) n
end FixedCoefficients
end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory CategoryTheory.Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Postcomposition of an ordinary reduct is the existing total map of the postcomposed transformation. -/
private theorem ordinary_total_postcomp {I : Type j} [Category.{h} I]
    {F : Iᵒᵖ ⥤ Cat.{v,u}} {C D : Type u} [Category.{v} C] [Category.{v} D]
    (α : F ⟶ (Functor.const Iᵒᵖ).obj (Cat.of C)) (M : C ⥤ D) :
    ordinaryTotalReduct F C α ⋙ M =
      ordinaryTotalReduct F D (α ≫ (Functor.const Iᵒᵖ).map M.toCatHom) := by
  simp only [ordinaryTotalReduct, ordinary_change_comp,
    Pseudofunctor.CoGrothendieck.map_comp_eq, Functor.assoc, constant_total_projection_square]
end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory.Specified
open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]

/-- Underlying whole native maps determine heterogeneous equality of property-retaining maps. -/
private theorem admissible_native_hom_heq {R : CommAlgCat.{u} k}
    {A B C D : AdmissibleDiagrams R K} (ac : A = C) (bd : B = D)
    {f : A ⟶ B} {g : C ⟶ D} (maps : HEq f.hom g.hom) : HEq f g := by
  subst C
  subst D
  exact heq_of_eq (ObjectProperty.hom_ext _ (eq_of_heq maps))

/-- Forgetting a generated property reflects equality of the whole functor, including all maps. -/
private theorem admissible_native_functor_eq {C : Type j} [Category.{h} C]
    {R : CommAlgCat.{u} k} {F G : C ⥤ AdmissibleDiagrams R K}
    (same : F ⋙ (admissibleProperty R K).ι = G ⋙ (admissibleProperty R K).ι) : F = G := by
  have objects (X : C) : F.obj X = G.obj X :=
    ObjectProperty.FullSubcategory.ext (Functor.congr_obj same X)
  exact Functor.hext objects (fun X Y f => admissible_native_hom_heq (objects X) (objects Y)
    (Functor.hcongr_hom same f))

section FixedCoefficients
variable (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)

/-- Every theory arrow preserves the property generated by the whole original named reduct. -/
private def admissibleReductTransformation (R : CommAlgCat.{u} k) : mixedModels E R ⟶
    (Functor.const Jᵒᵖ).obj (Cat.of (AdmissibleDiagrams R K)) where
  app X := (admissibleFixedReduct (P := E.obj X.unop) (names X.unop) R).toCatHom
  naturality {X Y} f := by
    apply Cat.ext
    change ((Specified.nativeModels R).map (E.map f.unop).op).toFunctor ⋙ admissibleFixedReduct (names Y.unop) R =
      admissibleFixedReduct (names X.unop) R ⋙ 𝟭 _
    rw [Functor.comp_id]
    apply admissible_native_functor_eq
    change ((Specified.nativeModels R).map (E.map f.unop).op).toFunctor ⋙ fixedReduct (names Y.unop) R = fixedReduct (names X.unop) R
    rw [← rep_eq f.unop]
    exact RawShared.fixedPullbackSquare (rep f.unop) (names Y.unop) (names X.unop)
      (kept f.unop) (keptRelations f.unop) (keptPartials f.unop) R

/-- Forgetting the ordinary admissible row reads the same original whole reduct transformation. -/
private theorem admissible_reduct_transformation_forget (R : CommAlgCat.{u} k) :
    admissibleReductTransformation E names rep rep_eq kept keptRelations keptPartials R ≫
        (Functor.const Jᵒᵖ).map (admissibleProperty R K).ι.toCatHom =
      fixedReductTransformation E names rep rep_eq kept keptRelations keptPartials R := by
  apply NatTrans.ext
  funext X
  rfl

/-- The ordinary assembly retains exactly the already generated admissible whole reduct. -/
private theorem admissible_total_ordinary (R : CommAlgCat.{u} k) :
    admissibleFixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R =
      NativeFixedReduct.ordinaryTotalReduct (mixedModels E R) (AdmissibleDiagrams R K)
        (admissibleReductTransformation E names rep rep_eq kept keptRelations keptPartials R) := by
  apply admissible_native_functor_eq
  rw [admissible_fixed_total_reduct_forget,
    NativeFixedReduct.ordinary_total_postcomp, admissible_reduct_transformation_forget]
  rfl

/-- All original admissible data and all whole H satisfy the actual total coefficient square. -/
theorem fixed_total_coefficient_square {R S : CommAlgCat.{u} k} (b : R ⟶ S) :
    admissibleFixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R ⋙ admissibleDataChange b =
      mixedTotalCoefficientChange E b ⋙
        admissibleFixedTotalReduct E names rep rep_eq kept keptRelations keptPartials S := by
  let αR := admissibleReductTransformation E names rep rep_eq kept keptRelations keptPartials R
  let αS := admissibleReductTransformation E names rep rep_eq kept keptRelations keptPartials S
  let β : mixedModels E R ⟶ mixedModels E S := {
    app X := (coefficientChange (E.obj X.unop) b).toCatHom
    naturality {X Y} f := (tensorRows k).square b (E.op.map f) }
  let γ := (Functor.const Jᵒᵖ).map (admissibleDataChange (K := K) b).toCatHom
  have rowSquare : αR ≫ γ = β ≫ αS := by
    apply NatTrans.ext
    funext X
    apply Cat.ext
    exact admissibleFixedCoefficientSquare (P := E.obj X.unop) (names X.unop) b
  have strongβ : NativeFixedReduct.ordinaryChange β = (mixedCoefficientFamily E).map b.toLoc := by
    exact NativeFixedReduct.ordinary_row_coefficient_change ((tensorRows k).reindex E.op) b
  rw [admissible_total_ordinary, admissible_total_ordinary]
  change NativeFixedReduct.ordinaryTotalReduct (mixedModels E R) (AdmissibleDiagrams R K) αR ⋙
      admissibleDataChange b =
    Pseudofunctor.CoGrothendieck.map ((mixedCoefficientFamily E).map b.toLoc) ⋙
      NativeFixedReduct.ordinaryTotalReduct (mixedModels E S) (AdmissibleDiagrams S K) αS
  rw [← strongβ, NativeFixedReduct.ordinary_total_postcomp, rowSquare]
  simp only [NativeFixedReduct.ordinaryTotalReduct, NativeFixedReduct.ordinary_change_comp,
    Pseudofunctor.CoGrothendieck.map_comp_eq, Functor.assoc]

/-- Scalar transport retains every original model in its whole fixed fiber; the native admission proof is generated, not an extra field. -/
def fixedTotalCoefficientChange {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : AdmissibleDiagrams R K) :
    FixedTotal E names rep rep_eq kept keptRelations keptPartials R data.obj ⥤
      FixedTotal E names rep rep_eq kept keptRelations keptPartials S ((admissibleDataChange b).obj data).obj :=
  (admissibleFixedTotalEquivalence E names rep rep_eq kept keptRelations keptPartials R data).inverse ⋙
    NativeFixedReduct.transport
      (admissibleFixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R)
      (admissibleFixedTotalReduct E names rep rep_eq kept keptRelations keptPartials S)
      (mixedTotalCoefficientChange E b) (admissibleDataChange b)
      (fixed_total_coefficient_square E names rep rep_eq kept keptRelations keptPartials b) data ⋙
    (admissibleFixedTotalEquivalence E names rep rep_eq kept keptRelations keptPartials S
      ((admissibleDataChange b).obj data)).functor

/-- The actual fixed coefficient functor retains the whole original ambient native model. -/
theorem fixed_total_coefficient_object {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : AdmissibleDiagrams R K)
    (X : FixedTotal E names rep rep_eq kept keptRelations keptPartials R data.obj) :
    ((fixedTotalCoefficientChange E names rep rep_eq kept keptRelations keptPartials b data).obj X).val =
      (mixedTotalCoefficientChange E b).obj X.val := rfl

/-- Every original primitive map, including all specified submodules and values, has its existing native coefficient image. -/
theorem fixed_total_coefficient_map {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : AdmissibleDiagrams R K)
    {X Y : FixedTotal E names rep rep_eq kept keptRelations keptPartials R data.obj} (H : X ⟶ Y) :
    ((fixedTotalCoefficientChange E names rep rep_eq kept keptRelations keptPartials b data).map H).val =
      (mixedTotalCoefficientChange E b).map H.val := rfl
end FixedCoefficients
end SHIGURE.SemanticChanges.TensorTheory.Specified

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory Opposite

/-- The ordinary total map formula fixes the original data exactly when its
original state fixes the canonical pointwise pullback of those same data. -/
private theorem ordinary_total_state_fixed_iff
    {J : Type j} [Category.{h} J]
    (F : Jᵒᵖ ⥤ Cat.{v,u}) (C : Type u) [Category.{v} C]
    (α : F ⟶ (Functor.const Jᵒᵖ).obj (Cat.of C))
    (data : C) {i l : J} (f : i ⟶ l)
    (X : (α.app (op i)).toFunctor.Fiber data)
    (Y : (α.app (op l)).toFunctor.Fiber data)
    (H : X.val ⟶ (F.map f.op).toFunctor.obj Y.val) :
    ((α.app (op i)).toFunctor.map H ≫
          (eqToIso (α.naturality f.op)).hom.toNatTrans.app Y.val) ≫
        eqToHom Y.property = eqToHom X.property ↔
      Fixes (α.app (op i)).toFunctor X
        ((transport (α.app (op l)).toFunctor (α.app (op i)).toFunctor
          (F.map f.op).toFunctor (𝟭 C)
          (congrArg Cat.Hom.toFunctor (α.naturality f.op)).symm data).obj Y) H := by
  dsimp only [Fixes]
  simp only [Category.assoc, eqToIso.hom, Cat.eqToHom_app, eqToHom_trans]


/-- Every original arrow in the total fixed fiber supplies its original state
as a morphism of the canonical pointwise fixed fiber. No square is supplied. -/
def ordinaryFixedTotalState
    {J : Type j} [Category.{h} J]
    (F : Jᵒᵖ ⥤ Cat.{v,u}) (C : Type u) [Category.{v} C]
    (α : F ⟶ (Functor.const Jᵒᵖ).obj (Cat.of C)) (data : C)
    {X Y : (ordinaryTotalReduct F C α).Fiber data} (H : X ⟶ Y) :
    (Functor.Fiber.mk (p := (α.app (op X.val.base)).toFunctor)
      (a := X.val.fiber) X.property) ⟶
      (transport (α.app (op Y.val.base)).toFunctor (α.app (op X.val.base)).toFunctor
        (F.map H.val.base.op).toFunctor (𝟭 C)
        (congrArg Cat.Hom.toFunctor (α.naturality H.val.base.op)).symm data).obj
          (Functor.Fiber.mk (p := (α.app (op Y.val.base)).toFunctor)
            (a := Y.val.fiber) Y.property) := by
  let source : (α.app (op X.val.base)).toFunctor.Fiber data :=
    ⟨X.val.fiber, X.property⟩
  let target : (α.app (op Y.val.base)).toFunctor.Fiber data :=
    ⟨Y.val.fiber, Y.property⟩
  have fixed := (fixes_iff (ordinaryTotalReduct F C α) X Y H.val).2 H.property
  dsimp only [Fixes] at fixed
  rw [ordinary_total_reduct_map F C α H.val] at fixed
  have stateFixed := (ordinary_total_state_fixed_iff F C α data H.val.base
    source target H.val.fiber).1 fixed
  let pulled := (transport
    (α.app (op Y.val.base)).toFunctor (α.app (op X.val.base)).toFunctor
    (F.map H.val.base.op).toFunctor (𝟭 C)
    (congrArg Cat.Hom.toFunctor (α.naturality H.val.base.op)).symm data).obj target
  have stateLift := (fixes_iff (α.app (op X.val.base)).toFunctor
    source pulled H.val.fiber).1 stateFixed
  exact ⟨H.val.fiber, stateLift⟩

end SHIGURE.SemanticChanges.NativeFixedReduct
