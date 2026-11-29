import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualRelationAmbient
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualQCSourceFramePackages

/-! # Original local source transport preserves the actual ambient action

The native ambient diagram and the constructed chart frames imply the local
QC inclusion equation. The proof is checked before original residual modules
and their atlas counits are substituted.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualRelationLocalComparisons
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Opposite SchemeDescent
open StackGeometry
universe u
/-- The genuine QC module pseudofunctor containing the original full sources. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Original chart and ambient squares imply the conjugated source square
by cancellation of the actual invertible last ambient comparison. -/
private theorem comparison_square {K : Type*} [Category* K]
    {S T A B Cs Ct Ci Cj Z : K} (a : S ≅ A) (b : T ≅ B) (θ : A ≅ B)
    (Fi : Cs ≅ Ci) (Fj : Ct ≅ Cj) (ri : Ci ⟶ Z) (rj : Cj ⟶ Z) [IsIso rj]
    (ms : S ⟶ Cs) (mt : T ⟶ Ct) (ni : A ⟶ Ci) (nj : B ⟶ Cj) (act : Cs ⟶ Ct)
    (ha : a.hom ≫ ni = ms ≫ Fi.hom) (hb : b.hom ≫ nj = mt ≫ Fj.hom)
    (row : θ.hom ≫ nj ≫ rj = ni ≫ ri)
    (ambient : act ≫ Fj.hom ≫ rj = Fi.hom ≫ ri) :
    (a ≪≫ θ ≪≫ b.symm).hom ≫ mt = ms ≫ act := by
  apply (cancel_mono (Fj.hom ≫ rj)).1
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  calc
    a.hom ≫ θ.hom ≫ b.inv ≫ mt ≫ Fj.hom ≫ rj =
        a.hom ≫ θ.hom ≫ b.inv ≫ (mt ≫ Fj.hom) ≫ rj := by simp only [Category.assoc]
    _ = a.hom ≫ θ.hom ≫ b.inv ≫ (b.hom ≫ nj) ≫ rj :=
      congrArg (fun z => a.hom ≫ θ.hom ≫ b.inv ≫ z ≫ rj) hb.symm
    _ = a.hom ≫ θ.hom ≫ nj ≫ rj := by simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = a.hom ≫ ni ≫ ri := congrArg (a.hom ≫ ·) row
    _ = ms ≫ Fi.hom ≫ ri := by rw [← Category.assoc, ha, Category.assoc]
    _ = ms ≫ act ≫ Fj.hom ≫ rj := congrArg (ms ≫ ·) ambient.symm

section SourceComparison
variable {X Y W Xi Xj : Scheme.{u}} (a b : Y ⟶ X) (u : W ⟶ Y)
    (fi : Xi ⟶ X) (fj : Xj ⟶ X) (l : W ⟶ Xi) (r : W ⟶ Xj)
    (hl : l ≫ fi = u ≫ a) (hr : r ≫ fj = u ≫ b)
    (M : Q.obj (.mk (op X))) (Mi : Q.obj (.mk (op Xi))) (Mj : Q.obj (.mk (op Xj)))
    (ei : (Q.map fi.op.toLoc).toFunctor.obj M ≅ Mi)
    (ej : (Q.map fj.op.toLoc).toFunctor.obj M ≅ Mj)
    (V : Q.obj (.mk (op X))) (m : M ⟶ V)
    (ni : Mi ⟶ (Q.map fi.op.toLoc).toFunctor.obj V)
    (nj : Mj ⟶ (Q.map fj.op.toLoc).toFunctor.obj V)
    (hi : ei.hom ≫ ni = (Q.map fi.op.toLoc).toFunctor.map m)
    (hj : ej.hom ≫ nj = (Q.map fj.op.toLoc).toFunctor.map m)
    (θ : (Q.map l.op.toLoc).toFunctor.obj Mi ≅ (Q.map r.op.toLoc).toFunctor.obj Mj)

/-- The full original source frames conjugate the given chart source comparison. -/
def comparisonIso :
    (Q.map u.op.toLoc).toFunctor.obj ((Q.map a.op.toLoc).toFunctor.obj M) ≅
      (Q.map u.op.toLoc).toFunctor.obj ((Q.map b.op.toLoc).toFunctor.obj M) :=
  (ResidualQCSourceFramePackages.ofCompatible a u fi l hl M Mi ei V m ni hi).sourceIso ≪≫
    θ ≪≫ (ResidualQCSourceFramePackages.ofCompatible b u fj r hr M Mj ej V m nj hj).sourceIso.symm
end SourceComparison

/-- Original chart embedding compatibility and the actual ambient relation
force the constructed full-source comparison to preserve the ambient action. -/
theorem comparisonIso_inclusion {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian)
    (hCoh : E.IsCoherent) (hF : ∀ Y, IsGroupoid (F.obj (.mk (op Y))))
    {X Y W Xi Xj : Scheme.{u}} (x : F.obj (.mk (op X))) (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (u : W ⟶ Y) (fi : Xi ⟶ X) (fj : Xj ⟶ X) (l : W ⟶ Xi) (r : W ⟶ Xj)
    (hl : l ≫ fi = u ≫ a) (hr : r ≫ fj = u ≫ b)
    (M : Q.obj (.mk (op X))) (Mi : Q.obj (.mk (op Xi))) (Mj : Q.obj (.mk (op Xj)))
    (ei : (Q.map fi.op.toLoc).toFunctor.obj M ≅ Mi)
    (ej : (Q.map fj.op.toLoc).toFunctor.obj M ≅ Mj)
    (m : M ⟶ ⟨E.module ⟨X,x⟩, hQC ⟨X,x⟩⟩)
    (ni : Mi ⟶ (Q.map fi.op.toLoc).toFunctor.obj ⟨E.module ⟨X,x⟩, hQC ⟨X,x⟩⟩)
    (nj : Mj ⟶ (Q.map fj.op.toLoc).toFunctor.obj ⟨E.module ⟨X,x⟩, hQC ⟨X,x⟩⟩)
    (hi : ei.hom ≫ ni = (Q.map fi.op.toLoc).toFunctor.map m)
    (hj : ej.hom ≫ nj = (Q.map fj.op.toLoc).toFunctor.map m)
    (θ : (Q.map l.op.toLoc).toFunctor.obj Mi ≅ (Q.map r.op.toLoc).toFunctor.obj Mj)
    (row : θ.hom.hom ≫ (Scheme.Modules.pullback r).map
          (nj.hom ≫ E.transition (CoGrothendieck.cartesianLift x fj)) ≫
            E.transition (ResidualRelationArrows.rightArrow x a b α u fj r hr) =
        (Scheme.Modules.pullback l).map (ni.hom ≫ E.transition (CoGrothendieck.cartesianLift x fi)) ≫
          E.transition (ResidualRelationArrows.leftArrow x a u fi l hl)) :
    (comparisonIso a b u fi fj l r hl hr M Mi Mj ei ej ⟨E.module ⟨X,x⟩, hQC ⟨X,x⟩⟩ m ni nj hi hj θ).hom ≫
        (Q.map u.op.toLoc).toFunctor.map ((Q.map b.op.toLoc).toFunctor.map m) =
      (Q.map u.op.toLoc).toFunctor.map ((Q.map a.op.toLoc).toFunctor.map m) ≫
        (Q.map u.op.toLoc).toFunctor.map
          ((StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x).hom a b α.hom) := by
  let pi := ResidualQCSourceFramePackages.ofCompatible a u fi l hl M Mi ei
    ⟨E.module ⟨X,x⟩, hQC ⟨X,x⟩⟩ m ni hi
  let pj := ResidualQCSourceFramePackages.ofCompatible b u fj r hr M Mj ej
    ⟨E.module ⟨X,x⟩, hQC ⟨X,x⟩⟩ m nj hj
  let U := (quasiCoherentModulesProperty.prop (.mk (op W))).ι
  let ai := U.mapIso pi.sourceIso
  let bj := U.mapIso pj.sourceIso
  let ti := U.mapIso θ
  let Fi := U.mapIso pi.ambientIso
  let Fj := U.mapIso pj.ambientIso
  let gi := ResidualRelationArrows.leftArrow x a u fi l hl
  let gj := ResidualRelationArrows.rightArrow x a b α u fj r hr
  let ri := (Scheme.Modules.pullback l).map (E.transition (CoGrothendieck.cartesianLift x fi)) ≫ E.transition gi
  let rj := (Scheme.Modules.pullback r).map (E.transition (CoGrothendieck.cartesianLift x fj)) ≫ E.transition gj
  let ms := (Scheme.Modules.pullback u).map ((Scheme.Modules.pullback a).map m.hom)
  let mt := (Scheme.Modules.pullback u).map ((Scheme.Modules.pullback b).map m.hom)
  let nli := (Scheme.Modules.pullback l).map ni.hom
  let nrj := (Scheme.Modules.pullback r).map nj.hom
  let act := (Scheme.Modules.pullback u).map
    (((StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x).hom a b α.hom).hom)
  haveI : IsIso (E.transition (CoGrothendieck.cartesianLift x fj)) := hCart _
  haveI : IsIso (E.transition gj) := hCart _
  haveI : IsIso rj := by dsimp only [rj]; infer_instance
  have ha : ai.hom ≫ nli = ms ≫ Fi.hom := congrArg (fun f => f.hom) pi.inclusion
  have hb : bj.hom ≫ nrj = mt ≫ Fj.hom := congrArg (fun f => f.hom) pj.inclusion
  have row' : ti.hom ≫ nrj ≫ rj = nli ≫ ri := by
    simpa only [Functor.map_comp, Category.assoc] using row
  have ambient : act ≫ Fj.hom ≫ rj = Fi.hom ≫ ri := by
    change act ≫ pj.ambientIso.hom.hom ≫ rj = pi.ambientIso.hom.hom ≫ ri
    rewrite [pi.ambient_native, pj.ambient_native]
    exact ResidualRelationAmbient.relationAmbientFrame_comm E hQC hCart hCoh hF x a b α u fi fj l r hl hr
  have result := comparison_square ai bj ti Fi Fj ri rj ms mt nli nrj act ha hb row' ambient
  apply ObjectProperty.hom_ext
  exact result

end SHIGURE.StackQuantities.ResidualRelationLocalComparisons
