import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientSupportStages
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientForget
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport

/-! # Native reading of subsequent coefficient stages with original support -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization

/-- Combine compatibility with the full subcategory inclusions and the native forgetful square to
read a later coefficient stage in Setting 7.1. -/
private theorem lift_stage_forget {C D E F : Type*}
    [Category C] [Category D] [Category E] [Category F]
    {P : ObjectProperty C} {Q : ObjectProperty D}
    (lift : P.FullSubcategory ⥤ Q.FullSubcategory) (image : C ⥤ D)
    (forgetSource : C ⥤ E) (forgetTarget : D ⥤ F) (ambient : E ⥤ F)
    (included : lift ⋙ Q.ι = P.ι ⋙ image)
    (native : image ⋙ forgetTarget = forgetSource ⋙ ambient) :
    lift ⋙ (Q.ι ⋙ forgetTarget) = (P.ι ⋙ forgetSource) ⋙ ambient := by
  calc
    _ = (lift ⋙ Q.ι) ⋙ forgetTarget := (Functor.assoc lift Q.ι forgetTarget).symm
    _ = (P.ι ⋙ image) ⋙ forgetTarget := congrArg (fun G => G ⋙ forgetTarget) included
    _ = P.ι ⋙ (image ⋙ forgetTarget) := Functor.assoc P.ι image forgetTarget
    _ = P.ι ⋙ (forgetSource ⋙ ambient) := congrArg (fun G => P.ι ⋙ G) native
    _ = _ := (Functor.assoc P.ι forgetSource ambient).symm

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)

variable {S T : CommAlgCat.{u} k} (data : AdmissibleDiagrams S K) (c : S ⟶ T)

local notation "nextData" => ObjectProperty.FullSubcategory.obj (Functor.obj (admissibleDataChange c) data)
local notation "support" d:max =>
  originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw d
local notation "strictForget" B:max d:max =>
  FixedRetained.forgetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials) B d
local notation "stage" =>
  supportedNativeCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data c
local notation "ambientStage" => Specified.mixedTotalCoefficientChange (restrictedTheoryFunctor A U) c

/-- Passing to a further admitted coefficient image never changes how the
originally supported objects and arrows read in the actual native total. -/
theorem supportedNativeCoefficient_forget :
    stage ⋙ ((support nextData).ι ⋙ strictForget T nextData) =
      ((support data.obj).ι ⋙ strictForget S data.obj) ⋙ ambientStage := by
  let P := support data.obj
  let Q := support nextData
  let image := FixedRetained.nativeTotalCoefficientChange A U names (@kept) (@trees)
    (@keptRelations) (@keptPartials) S data c
  have included : stage ⋙ Q.ι = P.ι ⋙ image := rfl
  exact lift_stage_forget stage image (strictForget S data.obj) (strictForget T nextData) ambientStage
    included (FixedRetained.nativeTotalCoefficient_forget A U names (@kept) (@trees)
      (@keptRelations) (@keptPartials) c data)

/-- Read every path nerve cell of the subsequent supported image using actual
native coefficient transport. -/
def supportedNativeCoefficientNerve_readback (n : ℕ) :
    changeNerveMap stage n ⋙
        changeNerveMap ((support nextData).ι ⋙ strictForget T nextData) n ≅
      changeNerveMap ((support data.obj).ι ⋙ strictForget S data.obj) n ⋙
        changeNerveMap ambientStage n :=
  (changeNerveMapComp stage ((support nextData).ι ⋙ strictForget T nextData) n).symm ≪≫
    changeNerveMapIso (eqToIso (supportedNativeCoefficient_forget A U names (@kept) (@trees)
      (@keptRelations) (@keptPartials) R raw data c)) n ≪≫
    changeNerveMapComp ((support data.obj).ι ⋙ strictForget S data.obj) ambientStage n

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
