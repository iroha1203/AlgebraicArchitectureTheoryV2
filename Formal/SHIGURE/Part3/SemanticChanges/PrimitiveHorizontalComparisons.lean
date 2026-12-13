import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalTotal
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonGroupoid

/-! # Horizontal composition of all primitive comparison squares

Construction 7.5 and Theorem 7.7: two raw carrier squares, at three
independently chosen endpoint pairs, induce the square for the horizontal
composite. The shared middle isomorphism is input data and disappears by
substitution in the carrier calculation. The construction preserves the two
outer isomorphisms and is compatible with identity and vertical composition.

## Implementation notes

The input is the two pointwise equations with a common middle isomorphism,
rather than a preassembled comparison of composites. This exposes the
calculation that supplies that comparison and retains every raw square.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {S T U : Theory.{u}} {i : Interpretation S T} {j : Interpretation T U}
  {A A' A'' : Model S} {B B' B'' : Model T} {C C' C'' : Model U}

/-- Theorem 7.7 on all raw comparison squares. The two primitive equations
are the comparison premises of Construction 7.5, with independent endpoints.
The shared middle isomorphism is eliminated in the displayed calculation. -/
def primitiveHorizontalComparison
    (H : PrimitiveModelMap i A B) (H' : PrimitiveModelMap i A' B')
    (K : PrimitiveModelMap j B C) (K' : PrimitiveModelMap j B' C')
    (a : A ≅ A') (b : B ≅ B') (c : C ≅ C')
    (hH : ∀ s x, H'.onSort s (a.hom.hom.onSort s x) =
      b.hom.hom.onSort (i.onSort s) (H.onSort s x))
    (hK : ∀ t y, K'.onSort t (b.hom.hom.onSort t y) =
      c.hom.hom.onSort (j.onSort t) (K.onSort t y)) :
    PrimitiveComparison ⟨A, C, primitiveHorizontal H K⟩
      ⟨A', C', primitiveHorizontal H' K'⟩ where
  sourceIso := a
  targetIso := c
  comm s x := by
    change K'.onSort (i.onSort s) (H'.onSort s (a.hom.hom.onSort s x)) =
      c.hom.hom.onSort (j.onSort (i.onSort s))
        (K.onSort (i.onSort s) (H.onSort s x))
    rw [hH s x, hK (i.onSort s) (H.onSort s x)]

/-- Theorem 7.7 source rule. For two squares sharing a middle comparison, horizontal composition
keeps the first square's source isomorphism. -/
@[simp] theorem primitiveHorizontalComparison_sourceIso
    (H : PrimitiveModelMap i A B) (H' : PrimitiveModelMap i A' B')
    (K : PrimitiveModelMap j B C) (K' : PrimitiveModelMap j B' C')
    (a : A ≅ A') (b : B ≅ B') (c : C ≅ C') (hH) (hK) :
    (primitiveHorizontalComparison H H' K K' a b c hH hK).sourceIso = a := rfl

/-- Theorem 7.7 target rule. The second square supplies the outer target isomorphism once the common
middle comparison has been used for pasting. -/
@[simp] theorem primitiveHorizontalComparison_targetIso
    (H : PrimitiveModelMap i A B) (H' : PrimitiveModelMap i A' B')
    (K : PrimitiveModelMap j B C) (K' : PrimitiveModelMap j B' C')
    (a : A ≅ A') (b : B ≅ B') (c : C ≅ C') (hH) (hK) :
    (primitiveHorizontalComparison H H' K K' a b c hH hK).targetIso = c := rfl

/-- The raw horizontal square is precisely the square between the recovered
actual model arrows, with the outer endpoint isomorphisms unchanged. -/
theorem primitiveHorizontalComparison_model_square
    (H : PrimitiveModelMap i A B) (H' : PrimitiveModelMap i A' B')
    (K : PrimitiveModelMap j B C) (K' : PrimitiveModelMap j B' C')
    (a : A ≅ A') (b : B ≅ B') (c : C ≅ C')
    (hH : ∀ s x, H'.onSort s (a.hom.hom.onSort s x) =
      b.hom.hom.onSort (i.onSort s) (H.onSort s x))
    (hK : ∀ t y, K'.onSort t (b.hom.hom.onSort t y) =
      c.hom.hom.onSort (j.onSort t) (K.onSort t y)) :
    a.hom ≫ (primitiveHorizontal H' K').toModelHom =
      (primitiveHorizontal H K).toModelHom ≫ (j.comp i).pullback.map c.hom :=
  (PrimitiveComparison.comm_iff
    (X := ⟨A, C, primitiveHorizontal H K⟩)
    (Y := ⟨A', C', primitiveHorizontal H' K'⟩) a c).1
    (primitiveHorizontalComparison H H' K K' a b c hH hK).comm

/-- Theorem 7.7 comparison helper. Substitute the first carrier equation into the second to verify
vertical composition at every translated sort. -/
theorem primitiveComparison_square_trans
    (H : PrimitiveModelMap i A B) (H' : PrimitiveModelMap i A' B')
    (H'' : PrimitiveModelMap i A'' B'')
    (a : A ≅ A') (a' : A' ≅ A'') (b : B ≅ B') (b' : B' ≅ B'')
    (h : ∀ s x, H'.onSort s (a.hom.hom.onSort s x) =
      b.hom.hom.onSort (i.onSort s) (H.onSort s x))
    (h' : ∀ s x, H''.onSort s (a'.hom.hom.onSort s x) =
      b'.hom.hom.onSort (i.onSort s) (H'.onSort s x)) :
    ∀ s x, H''.onSort s ((a ≪≫ a').hom.hom.onSort s x) =
      (b ≪≫ b').hom.hom.onSort (i.onSort s) (H.onSort s x) := by
  intro s x
  change H''.onSort s ((a.hom ≫ a'.hom).hom.onSort s x) =
    (b.hom ≫ b'.hom).hom.onSort (i.onSort s) (H.onSort s x)
  simp only [Model.comp_apply]
  rw [h', h]

/-- Identity endpoint comparisons give the actual identity comparison of
the composite in the full primitive comparison groupoid. -/
theorem primitiveHorizontalComparison_refl
    (H : PrimitiveModelMap i A B) (K : PrimitiveModelMap j B C) :
    primitiveHorizontalComparison H H K K (Iso.refl A) (Iso.refl B) (Iso.refl C)
      (fun _ _ => rfl) (fun _ _ => rfl) =
      PrimitiveComparison.refl ⟨A, C, primitiveHorizontal H K⟩ := by
  apply PrimitiveComparison.ext
  · simp only [primitiveHorizontalComparison_sourceIso, PrimitiveComparison.refl_sourceIso]
  · simp only [primitiveHorizontalComparison_targetIso, PrimitiveComparison.refl_targetIso]

/-- Theorem 7.7 on comparisons: horizontal composition commutes with vertical
composition, including every raw square and both outer isomorphisms. The
composite input squares are derived by `primitiveComparison_square_trans`. -/
theorem primitiveHorizontalComparison_trans
    (H : PrimitiveModelMap i A B) (H' : PrimitiveModelMap i A' B')
    (H'' : PrimitiveModelMap i A'' B'')
    (K : PrimitiveModelMap j B C) (K' : PrimitiveModelMap j B' C')
    (K'' : PrimitiveModelMap j B'' C'')
    (a : A ≅ A') (a' : A' ≅ A'') (b : B ≅ B') (b' : B' ≅ B'')
    (c : C ≅ C') (c' : C' ≅ C'') (hH) (hH') (hK) (hK') :
    primitiveHorizontalComparison H H'' K K'' (a ≪≫ a') (b ≪≫ b') (c ≪≫ c')
      (primitiveComparison_square_trans H H' H'' a a' b b' hH hH')
      (primitiveComparison_square_trans K K' K'' b b' c c' hK hK') =
      (primitiveHorizontalComparison H H' K K' a b c hH hK).trans
        (primitiveHorizontalComparison H' H'' K' K'' a' b' c' hH' hK') := by
  apply PrimitiveComparison.ext
  · simp only [primitiveHorizontalComparison_sourceIso, PrimitiveComparison.trans_sourceIso]
  · simp only [primitiveHorizontalComparison_targetIso, PrimitiveComparison.trans_targetIso]

/-- An identity-interpretation primitive readout of an arbitrary model arrow.
This local construction connects existing fiber inclusion to primitive readout. -/
private def primitiveVertical {R : Theory.{u}} {M N : Model R} (h : M ⟶ N) :
    PrimitiveModelMap (Interpretation.identity R) M N :=
  PrimitiveModelMap.ofModelHom (h ≫ eqToHom
    (congrArg (fun F : Model R ⥤ Model R => F.obj N)
      (Interpretation.pullback_identity R).symm))

/-- The local identity-interpretation readout retains the original carrier map. -/
private theorem primitiveVertical_apply {R : Theory.{u}} {M N : Model R}
    (h : M ⟶ N) (s : R.signature.SortType) (x : M.obj.carrier s) :
    (primitiveVertical h).onSort s x = h.hom.onSort s x := by
  change (h ≫ eqToHom _).hom.onSort s x = _
  rw [Model.comp_apply, Model.eqToHom_apply]
  rfl

/-- The identity-interpretation readout is the existing mathlib fiber inclusion. -/
private theorem primitiveVertical_toTotalHom {R : Theory.{u}} {M N : Model R}
    (h : M ⟶ N) :
    (primitiveVertical h).toTotalHom =
      (HasFibers.ι (p := TotalModel.projection) R).map h := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext
    (primitiveVertical h).toTotalHom
    ((HasFibers.ι (p := TotalModel.projection) R).map h) rfl
  simp only [eqToHom_refl, Category.comp_id]
  change (PrimitiveModelMap.ofModelHom _).toModelHom =
    h ≫ TotalModel.state (𝟙 (TotalModel.ofModel R N))
  rw [PrimitiveModelMap.toModelHom_ofModelHom, TotalModel.state_id]

/-- Theorem 7.7 source calculation. Including a map from the source fiber lets a total composite be
evaluated by applying that map before the primitive family. -/
theorem primitiveTotal_inclusion_comp_apply (h : A ⟶ A')
    (H : PrimitiveModelMap i A' B) (s : S.signature.SortType)
    (x : A.obj.carrier s) :
    (TotalModel.state
      ((HasFibers.ι (p := TotalModel.projection) S).map h ≫ H.toTotalHom)).hom.onSort s x =
      H.onSort s (h.hom.onSort s x) := by
  have same := Pseudofunctor.CoGrothendieck.Hom.congr
    (congrArg (fun f : TotalModel.ofModel S A ⟶ TotalModel.ofModel S A' =>
      f ≫ H.toTotalHom) (primitiveVertical_toTotalHom h))
  have point := congrArg (fun k => k.hom.onSort s x) same
  dsimp only at point
  rw [Model.comp_apply, Model.eqToHom_apply] at point
  change (TotalModel.state ((primitiveVertical h).toTotalHom ≫ H.toTotalHom)).hom.onSort s x =
    (TotalModel.state
      ((HasFibers.ι (p := TotalModel.projection) S).map h ≫ H.toTotalHom)).hom.onSort s x at point
  exact point.symm.trans (by simpa only [primitiveVertical_apply] using
    primitiveHorizontal_total_comp_apply (primitiveVertical h) H s x)

/-- Theorem 7.7 target calculation. After including the target model map, evaluate it at the
translated sort on the output of the primitive family. -/
theorem primitiveTotal_comp_inclusion_apply (H : PrimitiveModelMap i A B)
    (h : B ⟶ B') (s : S.signature.SortType) (x : A.obj.carrier s) :
    (TotalModel.state
      (H.toTotalHom ≫ (HasFibers.ι (p := TotalModel.projection) T).map h)).hom.onSort s x =
      h.hom.onSort (i.onSort s) (H.onSort s x) := by
  have same := Pseudofunctor.CoGrothendieck.Hom.congr
    (congrArg (fun f : TotalModel.ofModel T B ⟶ TotalModel.ofModel T B' =>
      H.toTotalHom ≫ f) (primitiveVertical_toTotalHom h))
  have point := congrArg (fun k => k.hom.onSort s x) same
  dsimp only at point
  rw [Model.comp_apply, Model.eqToHom_apply] at point
  change (TotalModel.state (H.toTotalHom ≫ (primitiveVertical h).toTotalHom)).hom.onSort s x =
    (TotalModel.state
      (H.toTotalHom ≫ (HasFibers.ι (p := TotalModel.projection) T).map h)).hom.onSort s x at point
  exact point.symm.trans (by simpa only [primitiveVertical_apply] using
    primitiveHorizontal_total_comp_apply H (primitiveVertical h) s x)

/-- Every raw comparison square becomes the actual total-category square under
the existing model fiber inclusions. The primitive comparison supplies its
pointwise equation; no completed total square is assumed. -/
theorem primitiveComparison_total_square {X Y : PrimitiveChange i}
    (f : PrimitiveComparison X Y) :
    (HasFibers.ι (p := TotalModel.projection) S).map f.sourceIso.hom ≫
        Y.comparison.toTotalHom =
      X.comparison.toTotalHom ≫
        (HasFibers.ι (p := TotalModel.projection) T).map f.targetIso.hom := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext
    ((HasFibers.ι (p := TotalModel.projection) S).map f.sourceIso.hom ≫
      Y.comparison.toTotalHom)
    (X.comparison.toTotalHom ≫
      (HasFibers.ι (p := TotalModel.projection) T).map f.targetIso.hom)
    (by change (𝟙 S) ≫ Theory.ofInterpretation i = Theory.ofInterpretation i ≫ 𝟙 T
        rw [Category.id_comp, Category.comp_id])
  apply Model.hom_ext
  intro s x
  rw [Model.comp_apply, Model.eqToHom_apply]
  change (TotalModel.state
    ((HasFibers.ι (p := TotalModel.projection) S).map f.sourceIso.hom ≫
      Y.comparison.toTotalHom)).hom.onSort s x =
    (TotalModel.state (X.comparison.toTotalHom ≫
      (HasFibers.ι (p := TotalModel.projection) T).map f.targetIso.hom)).hom.onSort s x
  rw [primitiveTotal_inclusion_comp_apply, primitiveTotal_comp_inclusion_apply]
  exact f.comm s x

/-- Theorem 7.7 on actual total arrows: the raw horizontal comparison gives the
square for the two actual category composites, with its original outer endpoints. -/
theorem primitiveHorizontalComparison_total_square
    (H : PrimitiveModelMap i A B) (H' : PrimitiveModelMap i A' B')
    (K : PrimitiveModelMap j B C) (K' : PrimitiveModelMap j B' C')
    (a : A ≅ A') (b : B ≅ B') (c : C ≅ C')
    (hH : ∀ s x, H'.onSort s (a.hom.hom.onSort s x) =
      b.hom.hom.onSort (i.onSort s) (H.onSort s x))
    (hK : ∀ t y, K'.onSort t (b.hom.hom.onSort t y) =
      c.hom.hom.onSort (j.onSort t) (K.onSort t y)) :
    (HasFibers.ι (p := TotalModel.projection) S).map a.hom ≫
        (H'.toTotalHom ≫ K'.toTotalHom) =
      (H.toTotalHom ≫ K.toTotalHom) ≫
        (HasFibers.ι (p := TotalModel.projection) U).map c.hom := by
  rw [← primitiveHorizontal_toTotalHom H K, ← primitiveHorizontal_toTotalHom H' K']
  exact primitiveComparison_total_square
    (primitiveHorizontalComparison H H' K K' a b c hH hK)

end SHIGURE.SemanticChanges
