import Formal.SHIGURE.Part4.DoubleDescent.PolyGridDeclChart
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridCoeffChart
import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsEquations
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisTests
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeCollapse

/-! # Breaking each of the two unit conditions in Definition 10.4

## Implementation notes

Change only the source of each transition. For coefficients we test it
on the actual diagonal using the pseudofunctor comparisons. For declarations
the diagonal keeps every sort. Faithfulness detects the sign on any covers.
-/

noncomputable section
namespace SHIGURE.PolyGrid.Example
open AlgebraicGeometry CategoryTheory PolynomialRealizations PolyDecl.Example PolySupport
  SheafPolynomialBasicExamples PolyBridge.Example SchemeDescent
universe u v w t a b' c d

section
open SymmetricSheafDegreeExamples CategoryTheory.Limits
open SheafPolynomialQuadraticExamples (line)

/-- The zero operations admit simultaneous negation of the carriers. -/
private def sign : data ⟶ data where
  app _ _ := ObjectProperty.homMk (-𝟙 line)
  pres d _ := by
    cases d with
    | sort _ => trivial
    | total f => intro T p x; exact zero_comp
    | quantity q => intro T p x; exact zero_comp
    | relation r => exact nomatch r
    | partialOp p => exact nomatch p
    | law l => exact nomatch l

/-- Negating twice restores every sort. -/
private theorem twice : sign ≫ sign = 𝟙 data := by
  apply DeclFields.hom_ext
  intro s h
  apply ObjectProperty.hom_ext
  change -𝟙 line ≫ (-𝟙 line) = 𝟙 line
  simp

/-- An actual automorphism of the three-sort polynomial model over the
integers, distinguished on the state line by evaluating at one. -/
private theorem sign_example : ∃ e : model ≅ model, e.hom ≠ 𝟙 model := by
  let F := PolyBridge.fields (P := presentation) (fun _ => 1) zeroBounds base
    (DeclarationContext.full presentation)
  letI := PolyBridge.fields_isEquivalence (P := presentation) (fun _ => 1) zeroBounds base
    (DeclarationContext.full presentation)
  let z : data ≅ data := ⟨sign, sign, twice, twice⟩
  let E : F.obj model ≅ F.obj model := identify ≪≫ z ≪≫ identify.symm
  refine ⟨F.preimageIso E, fun h => ?_⟩
  have k : E.hom = 𝟙 _ := by
    rw [← F.map_preimage E.hom]
    exact (congrArg F.map h).trans (F.map_id _)
  have hs := congrArg (fun m => identify.inv ≫ m ≫ identify.hom) k
  simp only [E, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Iso.inv_hom_id_assoc, Category.comp_id] at hs
  change sign = identify.inv ≫ 𝟙 (PolyBridge.decompose model) ≫ identify.hom at hs
  rw [Category.id_comp, Iso.inv_hom_id] at hs
  have hn := congrArg (fun m : data ⟶ data =>
    (m.app .state (Set.mem_univ _)).hom) hs
  change -𝟙 line = 𝟙 line at hn
  let test := (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom
  have bad := congrArg (fun m : line ⟶ line =>
    test (m.val.app (Opposite.op ⊤) (1 : Γ(base, ⊤)))) hn
  change test (-1) = test 1 at bad
  norm_num [test] at bad

end

open Transition

section
variable {B : Type u} [Category.{v} B] {D : Type w} [Category.{t} D]
  {U : Type a} [Category.{b'} U] {T : Type c} [Category.{d} T] {p q : B ⥤ D}

/-- Change one end of the marked transition, keeping its charts. -/
private def twist (A : Data p q) (e : A.obj ≅ A.obj) : Data p q :=
  ⟨A.obj, p.mapIso e ≪≫ A.iso⟩

/-- Two normalized transitions can differ this way only if the change
disappears at the diagonal vertex. -/
private theorem onDiagonal (L : Tests p q U T) (A : Data p q) (e : A.obj ≅ A.obj)
    (h : L.valid A) (k : L.valid (twist A e)) : L.vertex.map e.hom = 𝟙 _ := by
  let s := L.diag.comparison.src.hom.app A.obj
  let t := L.diag.comparison.tgt.inv.app A.obj
  let G := L.diag.restrict
  have n : L.vertex.map e.hom ≫ s = s ≫ G.map (p.map e.hom) :=
    L.diag.comparison.src.hom.naturality e.hom
  have i : s ≫ G.map A.iso.hom ≫ t = 𝟙 _ := h.1
  have j : s ≫ G.map (p.map e.hom ≫ A.iso.hom) ≫ t = 𝟙 _ := k.1
  rw [G.map_comp, Category.assoc, ← Category.assoc, ← n,
    Category.assoc, i] at j
  exact (Category.comp_id _).symm.trans j

end

section
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)

/-- At each coefficient chart the declaration diagonal sees every original sort. -/
private theorem declSign {A : Data (grid C r b K).r
    (grid C r b K).s} (e : A.obj ≅ A.obj)
    (h : vertical C r b K A)
    (k : vertical C r b K (twist A e)) : e.hom = 𝟙 _ := by
  funext i a
  apply SheafPolynomialHom.ext
  funext s
  have u := ((valid_iff_edges (S := C.X a) r b K _).mp (h a)).1 i s.val s.property
  have z := ((valid_iff_edges (S := C.X a) r b K _).mp (k a)).1 i s.val s.property
  let g := (Inclusion.Native.meets P).right (K.piece i) (K.piece i)
  let t : DeclarationContext.Selected.SortName (WholeContext.Presentation.intersection K (i,i)) :=
    ⟨s.val,s.property,s.property⟩
  change ((restriction r b (C.X a) g).map (e.hom i a)).onSort t ≫ edge r b K
    ((atChart C r b K a).obj A) i i s.val s.property s.property = _ at z
  erw [restriction_map, u] at z
  exact (Category.comp_id _).symm.trans z

/-- On the coefficient diagonal one must still cancel identity pullback. -/
private theorem coeffSign {A : Data (grid C r b K).p
    (grid C r b K).q} (e : A.obj ≅ A.obj)
    (h : horizontal C r b K A)
    (k : horizontal C r b K (twist A e)) : e.hom = 𝟙 _ := by
  funext i a
  let F := PolyBridge.diagram r b (K.piece i)
  let B := (Family.atIndex (fun j : K.Index => PolyGrid.source C r b (K.piece j))
    (fun j : K.Index => PolyGrid.target C r b (K.piece j)) i).obj A
  have z := onDiagonal (CoeffPairs.Nerve.equations F C.f) B (Pi.isoApp e i)
    ((CoeffPairs.Nerve.equations_iff F C.f B).mpr (h i))
    ((CoeffPairs.Nerve.equations_iff F C.f _).mpr (k i))
  let t := Cat.Hom.toNatIso (F.mapId (.mk (Opposite.op (C.X a))))
  have n := t.hom.naturality (e.hom i a)
  have g : t.hom.app (B.obj a) ≫ e.hom i a = t.hom.app (B.obj a) := by
    exact n.symm.trans ((congrArg (fun m => m ≫ t.hom.app (B.obj a))
      (congrFun z a)).trans (Category.id_comp _))
  exact (cancel_epi (t.hom.app (B.obj a))).mp (g.trans (Category.comp_id _).symm)

end

section
variable {B : Type u} [Category.{v} B] {D : Type w} [Category.{t} D]
  {M : Type a} [Category.{b'} M] {p q : B ⥤ D}

/-- A faithful checked comparison takes the given automorphism to a
nontrivial change of the local models, thus breaking the unit test. -/
private theorem contrastOfSign (P : ObjectProperty (Data p q))
    (F : M ⥤ P.FullSubcategory) [F.Faithful] {X : M} (e : X ≅ X) (h : e.hom ≠ 𝟙 _)
    (detect : ∀ {A : Data p q} (g : A.obj ≅ A.obj), P A → P (twist A g) → g.hom = 𝟙 _) :
    ∃ A B, A.obj = B.obj ∧ P A ∧ ¬ P B := by
  let A := (F.obj X).obj
  let g := (F ⋙ P.ι ⋙ Transition.forget p q).mapIso e
  refine ⟨A, twist A g, rfl, (F.obj X).property, fun k => h (F.map_injective ?_)⟩
  rw [F.map_id]
  apply ObjectProperty.hom_ext
  apply Transition.hom_ext
  exact detect (A := A) g (F.obj X).property k

end

variable (C : FppfCover.{0,v} base)
  (K : DeclarationCover (DeclarationContext.full presentation))

/-- On the same polynomial charts the standard coefficient comparison
passes, whereas insertion of the sign at the source fails. -/
theorem horizontal_contrast :
    let P := horizontal C (fun _ => 1) zeroBounds K
    ∃ A B, A.obj = B.obj ∧ P A ∧ ¬ P B := by
  intro P
  let D := wholeContext (P := presentation) (fun _ => 1) zeroBounds base
  let E := D.compare K ⋙ (D.valid K).ι ⋙ Transition.forget _ _ ⋙
    coeffChart C (fun _ => 1) zeroBounds K
  letI := compare_equiv (fun _ => 1) zeroBounds base K
  letI := coeffChart_equiv C (fun _ => 1) zeroBounds K
  obtain ⟨e,h⟩ := sign_example
  exact contrastOfSign P E e h (coeffSign C (fun _ => 1) zeroBounds K)

/-- The same sign breaks the other unit test, over any fppf cover and
any declaration cover of the original three-sort model. -/
theorem vertical_contrast :
    let P := vertical C (fun _ => 1) zeroBounds K
    ∃ A B, A.obj = B.obj ∧ P A ∧ ¬ P B := by
  intro P
  let V := DeclarationContext.full presentation
  let F := PolyBridge.diagram (fun _ => 1) zeroBounds V
  let E := CoeffPairs.Nerve.compare F C.f ⋙ (CoeffPairs.Nerve.valid F C.f).ι ⋙
    Transition.forget _ _ ⋙ declChart C (fun _ => 1) zeroBounds K
  letI := piece_equiv C (fun _ => 1) zeroBounds V
  letI := declChart_equiv C (fun _ => 1) zeroBounds K
  obtain ⟨e,h⟩ := sign_example
  exact contrastOfSign P E e h (declSign C (fun _ => 1) zeroBounds K)

end SHIGURE.PolyGrid.Example
