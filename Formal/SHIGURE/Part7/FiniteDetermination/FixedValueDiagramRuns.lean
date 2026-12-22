import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueDiagrams

/-! # Running the fixed-value diagram search (Theorem 23.2)

## Implementation notes

Use the object equivalence with functors on the presented category and
the Hom equivalence with actual two-fiber comparisons. The original
procedures are read in table coordinates. The fixed-value requirements
are imposed directly on the semantic arrows, including both directions
of the chosen identification. Reusing the finite test as a semantic
specification would leave the passage from generators to all arrows
unchecked. The witnesses and their arrows remain independent components.
-/

universe u v w r s t z k l b c m

namespace SHIGURE.FiniteDetermination.Search.ValueNames

open CategoryTheory Observation Labeling Presentation

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {V : Type t} [Quiver.{z} V]
variable {W : Type k} [Quiver.{l} W]
variable {D : Diagram L P V} {R : HomRel (Paths V)} {K : HomRel (Paths W)}
variable {ι : Shape K ⥤ Shape R} {F : D.Fixed ι}
variable (d : ValueNames.{u,v,w,m} L)

/-- Read back an arbitrary native completion over a permitted type.
The induced functor on the readback data equals the original functor by
`Diagram.nativeEquiv`, and the specification uses its actual identification. -/
theorem completion_read_iff (p : Σ X : D.Native R, F.Fixing ((D.nativeEquiv R).symm X)) :
    d.DiagramValid ((completionEquiv F).symm p) ↔
      d.FixesCompletion F ((D.nativeEquiv R).symm p.1) p.2.2.val := by
  let q : F.Native := ⟨(D.nativeEquiv R).symm p.1,p.2⟩
  exact (d.diagram_valid_iff (F.nativeEquiv.symm q)).trans
    (iff_of_eq (congrArg (fun a : F.Native => d.FixesCompletion F a.1 a.2.2.val)
      (F.nativeEquiv.apply_symm_apply q)))

/-- Theorem 23.2 for an arbitrary original two-fiber arrow. The backwards
map reads all comparison tables, and the native test refers to the given arrow. -/
theorem square_read_iff {x y : F.Solution} (p : Diagram.Fixed.Solution.NativeSquare x y) :
    d.DiagramPreserves ((Diagram.Fixed.Solution.homEquiv x y).symm p) ↔ d.FixesSquare p := by
  rw [d.diagram_preserves_iff, Equiv.apply_symm_apply]

variable {B : Type b} [Groupoid.{c} B] (O : ObjectTests (F.Solution × B))

/-- The native objects of Theorem 23.2, with all original parameters and
witnesses, in the mode fixing observation and parameter sorts. -/
noncomputable abbrev DiagramRecord :=
  {p : (Σ X : D.Native R, F.Fixing ((D.nativeEquiv R).symm X)) × B //
    O.valid ((completionEquiv F).symm p.1,p.2) ∧
      d.FixesCompletion F ((D.nativeEquiv R).symm p.1.1) p.1.2.2.val}

omit [Groupoid B] in
/-- A failure at any actual arrow or fixed identification is recorded as an
admissibility failure. Independent evaluation failures remain in the same row. -/
theorem diagram_rejection (G : Generators V) (x : F.Solution × B)
    (hx : ¬ d.FixesCompletion F x.1.raw.ambient x.1.identification) :
    (d.diagramObjects G O).scan.failures x =
      .admissible :: (O.evaluation.scan .evaluation).failures x := by
  have e : d.diagramTest G x.1 = false := Bool.eq_false_iff.mpr
    (mt ((d.diagram_test_iff G x.1).trans (d.diagram_valid_iff x.1)).mp hx)
  change (if d.diagramTest G x.1 && O.admissible.test x then [] else [Check.admissible]) ++
    (O.evaluation.scan .evaluation).failures x = _
  rw [e]
  rfl

namespace DiagramLaws

section Equivalences

variable {d O} {C : ∀ x y : F.Solution × B, ComparisonTests ((x.1 ⟶ y.1) × (x.2 ⟶ y.2))}
variable (h : d.DiagramLaws O C) (G : Generators V)

/-- Theorem 23.2, exact recovery of all diagrams with fixed values.
The type names and original witness choices are not quotiented away. -/
noncomputable def records : (d.diagramRestrictions G O C h).Record ≃ d.DiagramRecord O :=
  (restrictedObjects (d.diagramRestrictions G O C h) (completionEquiv F)).trans
    (Equiv.subtypeEquivRight fun p => (d.diagram_objects_iff G O _).trans
      (and_congr_right fun _ => d.completion_read_iff p.1))

variable (x y z : (d.diagramRestrictions G O C h).Record)

/-- The object equivalence uses the listed diagram and its original witness. -/
theorem records_val :
    (h.records G x).val = (completionEquiv F x.data.1,x.data.2) := rfl

/-- The exact native Hom at a pair of accepted objects. The semantic
comparison retains the type name as well as its witness correspondence. -/
noncomputable abbrev Comparison :=
  {p : Diagram.Fixed.Solution.NativeSquare x.data.1 y.data.1 × (x.data.2 ⟶ y.data.2) //
    (C x.data y.data).valid ((Diagram.Fixed.Solution.homEquiv _ _).symm p.1,p.2) ∧
      d.FixesSquare p.1}

/-- Theorem 23.2, exact recovery of all actual fixed-value comparisons
over the accepted diagrams, including the allowed parameter and witness maps. -/
noncomputable def hom : (x ⟶ y) ≃ h.Comparison G x y :=
  (completionHom (d.diagramRestrictions G O C h) x y).trans
    (Equiv.subtypeEquivRight fun p => (d.diagram_comparisons_iff G C x.data y.data _).trans
      (and_congr_right fun _ => d.square_read_iff p.1))

/-- Each comparison uses exactly the prescribed global type, the native
comparison in Definition 8.11 and the same witness arrow. -/
theorem hom_val (f : x ⟶ y) :
    let p := (h.hom G x y f).val
    p.1.1 = f.val.1.val.val.1 ∧
      p.1.2.val = (Diagram.Fixed.Solution.native F).map f.val.1 ∧
      p.2 = f.val.2 := ⟨rfl,rfl,rfl⟩

/-- The composition of the computed rows acts as semantic composition on
the type, the entire natural comparison and the selected witness arrow. -/
theorem hom_comp (f : x ⟶ y) (g : y ⟶ z) :
    let p := (h.hom G x y f).val
    let q := (h.hom G y z g).val
    let a := (h.hom G x z (f ≫ g)).val
    a.1.1 = p.1.1 ≫ q.1.1 ∧ a.1.2.val = p.1.2.val ≫ q.1.2.val ∧ a.2 = p.2 ≫ q.2 :=
  ⟨rfl,(Diagram.Fixed.Solution.native F).map_comp f.val.1 g.val.1,rfl⟩

end Equivalences

section Output

variable {d} {T : D.FunctorTypes R} {A : Diagram.FixedTypes T ι} {q : TheoryEquality L}
variable {O : ObjectTests ((A.fixed q).Solution × B)}
variable {C : ∀ x y : (A.fixed q).Solution × B, ComparisonTests ((x.1 ⟶ y.1) × (x.2 ⟶ y.2))}
variable (h : d.DiagramLaws O C) (J : Catalogue I) (M : Catalogue P) (witnesses : Batch B)

/-- Theorem 23.2 with the types of Theorem 8.12. Every actual fixed-value
record, including the selected parameter and witness, occurs in this finite run. -/
theorem output_record (p : d.DiagramRecord O) :
    ∃ x ∈ (A.run q J M witnesses (d.diagramRestrictions T.graph O C h)).output.objects.values,
      h.records T.graph x = p :=
  ⟨(h.records T.graph).symm p,
    (A.run q J M witnesses (d.diagramRestrictions T.graph O C h)).output.objects.complete _,
    (h.records T.graph).apply_symm_apply p⟩

variable (x y z : (d.diagramRestrictions T.graph O C h).Record)

/-- Every original comparison with its witness correspondence occurs in
the Hom list at the given representatives, in the same run. -/
theorem output_arrow (p : h.Comparison T.graph x y) :
    let r := A.run q J M witnesses (d.diagramRestrictions T.graph O C h)
    ∃ f ∈ (r.output.arrows x y).values, h.hom T.graph x y f = p :=
  ⟨(h.hom T.graph x y).symm p,
    ((A.run q J M witnesses (d.diagramRestrictions T.graph O C h)).output.arrows x y).complete _,
    (h.hom T.graph x y).apply_symm_apply p⟩

/-- Theorem 23.2 for composable native comparisons. The row is computed
by the typed run, and its three projections are the original composites. -/
theorem output_row (p : h.Comparison T.graph x y) (t : h.Comparison T.graph y z) :
    let r := A.run q J M witnesses (d.diagramRestrictions T.graph O C h)
    let f := (h.hom T.graph x y).symm p
    let g := (h.hom T.graph y z).symm t
    let a := (h.hom T.graph x z (f ≫ g)).val
    ⟨x,y,z,f,g,f ≫ g⟩ ∈ r.output.compositions ∧
      a.1.1 = p.val.1.1 ≫ t.val.1.1 ∧ a.1.2.val = p.val.1.2.val ≫ t.val.1.2.val ∧
      a.2 = p.val.2 ≫ t.val.2 := by
  refine ⟨(A.run q J M witnesses (d.diagramRestrictions T.graph O C h)).output.complete _ _, ?_⟩
  have e := h.hom_comp T.graph x y z ((h.hom T.graph x y).symm p) ((h.hom T.graph y z).symm t)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
  exact e

/-- Even when several final tests fail, each violation of a fixed value
in a candidate is recorded at the position of its complete table and witness. -/
theorem rejection_position (a : (A.fixed q).Solution × B)
    (ha : ¬ d.FixesCompletion (A.fixed q) a.1.raw.ambient a.1.identification) :
    let r := A.run q J M witnesses (d.diagramRestrictions T.graph O C h)
    let e := product ((A.fixed q).enumerate T.tests J M) witnesses.objects
    ∃ i : Fin e.values.length, e.values.get i = a ∧
      r.finalLog[i.val]? = some (.admissible :: (O.evaluation.scan .evaluation).failures a) := by
  let e := product ((A.fixed q).enumerate T.tests J M) witnesses.objects
  obtain ⟨i,hi,he⟩ := (d.diagramObjects T.graph O).scan.position e a
  exact ⟨i,hi,he.trans (congrArg some (d.diagram_rejection O T.graph a ha))⟩

/-- A positive result is equivalent to existence in the prescribed mode
on actual functors and natural identifications. -/
theorem solve_iff :
    (A.run q J M witnesses (d.diagramRestrictions T.graph O C h)).solve.positive = true ↔
      Nonempty (d.DiagramRecord O) :=
  (A.run q J M witnesses (d.diagramRestrictions T.graph O C h)).solve_iff.trans
    (h.records T.graph).nonempty_congr

/-- Theorem 23.2, negative case. Replay checks every preceding block and
all final tests and excludes exactly the native solutions in the fixed mode. -/
theorem replay (log : List Block × Block) :
    let r := A.run q J M witnesses (d.diagramRestrictions T.graph O C h)
    r.replay log = true ↔ log = r.certificate ∧ IsEmpty (d.DiagramRecord O) :=
  (A.run q J M witnesses (d.diagramRestrictions T.graph O C h)).native_iff (h.records T.graph) log

end Output

end DiagramLaws

end SHIGURE.FiniteDetermination.Search.ValueNames
