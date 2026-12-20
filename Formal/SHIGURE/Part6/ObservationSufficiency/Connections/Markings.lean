import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Fixed
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Gluing

/-! # Descent with the two markings of the actual fixed-rule family

## Implementation notes

Start with the admissible subgroupoids attached to the independent rules.
First descend the diagram on the fixed declarations, then the chosen source
or target and its evaluation. Neither of the two identifications is required
to be an equality. Only the unrestricted records and the evaluation values
are subject to the locality assumptions.
-/

noncomputable section

namespace SHIGURE.SolutionFamily.FixedDescent

open CategoryTheory CategoryTheory.Limits ConstrainedChanges EvaluatedDescent

variable {S S' : RuleShape} {H : RuleData S} {H' : RuleData S'}
  [Groupoid (H.Data S.outputType)] [Groupoid (H'.Data S'.outputType)]
  {P : AdmissibleData H} {Q : AdmissibleData H'}
  {r : H.Data S.outputType ⥤ H'.Data S'.outputType}
  (h : Local r (P S.outputType) (Q S'.outputType))
  {K D D' : Type*} [Category K] [Category D] [Category D']
  {F : AdmissibleGroupoid H P ⥤ K ⥤ D} {G : AdmissibleGroupoid H' Q ⥤ K ⥤ D'}
  {d : K ⥤ D} {d' : K ⥤ D'} {W : (K ⥤ D) ⥤ K ⥤ D'}
  (w : h.allowed ⋙ G ≅ F ⋙ W) (θ : W.obj d ≅ d')
  {M N : Type*} [Category M] [Category N]
  {E : AdmissibleGroupoid H P ⥤ M} {E' : AdmissibleGroupoid H' Q ⥤ N}
  {T : M ⥤ N} (e : h.allowed ⋙ E' ≅ E ⋙ T)
  {U V : Type*} [Category U] [IsGroupoid U] [Category V] [IsGroupoid V]
  {i : U ⥤ M} {j : V ⥤ N}
  (A : Evaluation (fixedRule F d E i)) (B : Evaluation (fixedRule G d' E' j))
  {a : U} {b : V} (δ : T.obj (i.obj a) ≅ j.obj b)
  (f : A.values.obj a → B.values.obj b)
  (k : Local (Discrete.functor (fun x => Discrete.mk (f x)))
    (fun x => x.as ∈ A.allowed.obj a) (fun x => x.as ∈ B.allowed.obj b))
  (z : ∀ (c : EndpointFiber F d) (α : E.obj c.fst ≅ i.obj a),
    B.read b ((restrict h w θ).obj c) (e.app c.fst ≪≫ T.mapIso α ≪≫ δ) =
      f (A.read a c α))

/-- Restriction of the marked and evaluated records of Construction 20.5. -/
def restriction : Restriction A B a b where
  records := restrict h w θ
  models := T
  endpoint := square h w θ e
  mark := δ
  values := f
  allowed x := (k.test (Discrete.mk x)).mp
  read := z

variable [W.Full] [W.Faithful] [T.Full] [T.Faithful]

/-- Theorem 10.8 for the complete fixed-rule family. Full faithfulness on
diagrams and on models suffices for the two specified trivializations. -/
def gluing : A.family.obj ⟨a⟩ ≌ B.family.obj ⟨b⟩ :=
  let ρ := restriction h w θ e A B δ f k z
  letI : ρ.records.IsEquivalence := effective h w θ
  letI : ρ.models.Full := inferInstanceAs T.Full
  letI : ρ.models.Faithful := inferInstanceAs T.Faithful
  ρ.gluing k

/-- The original two marks and the value are all retained on restriction. -/
theorem gluing_marks (x : A.family.obj ⟨a⟩) :
    let y := (gluing h w θ e A B δ f k z).functor.obj x
    y.fst.fst.iso.hom = w.hom.app x.fst.fst.fst ≫ W.map x.fst.fst.iso.hom ≫ θ.hom ∧
    y.fst.iso.hom = e.hom.app x.fst.fst.fst ≫ T.map x.fst.iso.hom ≫ δ.hom ∧
    y.snd.as.val = f x.snd.as.val := ⟨rfl, rfl, rfl⟩

/-- No comparison of witnesses is discarded on passing through either of
the markings. -/
theorem gluing_map {x y : A.family.obj ⟨a⟩} (g : x ⟶ y) :
    ((gluing h w θ e A B δ f k z).functor.map g).fst.fst.fst.hom =
      r.map g.fst.fst.fst.hom := rfl

end SHIGURE.SolutionFamily.FixedDescent
