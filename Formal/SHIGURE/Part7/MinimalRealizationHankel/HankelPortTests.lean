import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelRankExamples

/-!
# Independent necessity of the two shift conditions in Theorem 23.10

## Implementation notes

The two-port unshifted map is the rank-one projector onto the named
axis `i`. Vary the input `j` and the output `k` of the one-letter entry
independently. The two tests detect exactly `j = i` and `k = i`. The
arguments take place in the sheaf category, using actual kernel and
image arrows. A dimension count would not distinguish these tests.
-/

namespace SHIGURE.MinimalScheme.DiagonalHankel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal RankOneHankel HankelTable

noncomputable section

/-- The empty-path minors cannot detect either shifted port. -/
theorem port_minors (X : Scheme.{0}) (i j k : Fin 2) :
    (portTable X i j k).Minors (fun _ => 1) := by
  intro s
  rw [unshifted_ports, ← unshifted X s i i]
  exact table_minors X i i s

variable {X : Scheme.{0}} {P Q W : X.Modules}

/-- A split output lets us test a shifted matrix by its input factor alone. -/
private theorem kills_iff_input (r a : P ⟶ W) (s b : W ⟶ Q)
    (z : Q ⟶ W) (hb : b ≫ z = 𝟙 _) :
    kernel.ι (r ≫ s) ≫ a ≫ b = 0 ↔ kernel.ι (r ≫ s) ≫ a = 0 := by
  constructor
  · intro e
    have m := congrArg (fun f => f ≫ z) e
    simpa only [Category.assoc, hb, Category.comp_id, zero_comp] using m
  · intro e
    rw [← Category.assoc, e, zero_comp]

/-- If the shifted image is contained, it also vanishes against every
output coordinate vanishing on the original map. -/
private theorem vanishes_of_lands (f g : P ⟶ Q) (z : Q ⟶ W) (hz : f ≫ z = 0)
    (h : ∃ m : image g ⟶ image f, m ≫ image.ι f = image.ι g) :
    g ≫ z = 0 := by
  obtain ⟨m, hm⟩ := h
  have hzero : image.ι f ≫ z = 0 :=
    zero_of_epi_comp (factorThruImage f) (by rw [image.fac_assoc, hz])
  rw [← image.fac g, Category.assoc, ← hm, Category.assoc, hzero, comp_zero, comp_zero]

/-- A shift reading a different input does not kill the original kernel.
A change of the output port alone has no effect on this condition. -/
theorem kills_iff_port (R : CommRingCat.{0}) [Nontrivial R] (i j k : Fin 2) :
    let a := portTable (Spec R) i j k
    kernel.ι (a.hankelMap ()) ≫ a.shiftedHankelMap (s := ()) (t := ()) () = 0 ↔ j = i := by
  intro a
  let X := Spec R
  let u := insert X j ≫ wordColumn X (fun _ => 2) (emptyColumn Loop () 0)
  dsimp only [a]
  rw [unshifted_ports, shifted_ports, kills_iff_input _ _ _ _ _ (outputMap_split X () k)]
  constructor
  · intro h
    by_contra hji
    have hu : u ≫ inputMap X () i = 0 := by
      exact (inputMap_pair X () j i).trans (if_neg hji)
    have hz : u ≫ inputMap X () i ≫ outputMap X () i = 0 := by
      rw [← Category.assoc, hu, zero_comp]
    apply line_nonzero R
    rw [← inputMap_split X () j]
    change u ≫ inputMap X () j = 0
    rw [← kernel.lift_ι _ u hz, Category.assoc, h, comp_zero]
  · rintro rfl
    have m := congrArg (fun f => f ≫
      (wordRow X (fun _ => 2) (emptyRow Loop () 0) ≫ read X j))
        (kernel.condition (inputMap X () j ≫ outputMap X () j))
    simpa only [Category.assoc, outputMap_split, Category.comp_id, zero_comp] using m

/-- A shift writing a different output fails the image condition.
A change of the input port alone leaves this condition intact. -/
theorem lands_iff_port (R : CommRingCat.{0}) [Nontrivial R] (i j k : Fin 2) :
    let a := portTable (Spec R) i j k
    let g := a.shiftedHankelMap (s := ()) (t := ()) ()
    (∃ m : image g ⟶ a.state (), m ≫ a.inclusion () = image.ι g) ↔ k = i := by
  let X := Spec R
  let u := insert X i ≫ wordColumn X (fun _ => 2) (emptyColumn Loop () 0)
  let z := wordRow X (fun _ => 2) (emptyRow Loop () 0) ≫ read X k
  let a := portTable X i j k
  let g := a.shiftedHankelMap (s := ()) (t := ()) ()
  change (∃ m : image g ⟶ image (a.hankelMap ()),
    m ≫ image.ι (a.hankelMap ()) = image.ι g) ↔ k = i
  constructor
  · intro h
    by_contra hki
    have hz : a.hankelMap () ≫ z = 0 := by
      rw [show a.hankelMap () = _ from unshifted_ports X () i j k]
      have hv : outputMap X () i ≫ z = 0 :=
        (outputMap_pair X () i k).trans (if_neg (Ne.symm hki))
      rw [Category.assoc, hv, comp_zero]
    have hh := vanishes_of_lands (a.hankelMap ()) g z hz h
    rw [show g = _ from shifted_ports X (s := ()) (t := ()) () i j k] at hh
    have hb : outputMap X () k ≫ z = 𝟙 _ := outputMap_split X () k
    rw [Category.assoc, hb, Category.comp_id] at hh
    apply line_nonzero R
    rw [← inputMap_split X () j, hh, comp_zero]
  · rintro rfl
    let F : MonoFactorisation g := {
      I := image (a.hankelMap ())
      m := image.ι (a.hankelMap ())
      e := inputMap X () j ≫ u ≫ factorThruImage (a.hankelMap ())
      fac := by
        have hu : u ≫ inputMap X () k = 𝟙 _ := inputMap_split X () k
        rw [Category.assoc, Category.assoc, image.fac]
        dsimp only [g, a]
        rw [unshifted_ports, shifted_ports, ← Category.assoc u, hu, Category.id_comp] }
    exact ⟨image.lift F, image.lift_fac F⟩

end

end SHIGURE.MinimalScheme.DiagonalHankel
