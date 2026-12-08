import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedCellTransport

/-! # Associativity of the actual fixed scalar and context compositors -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite NativeCopyingTotalCellReadout

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V W Z : D.ClosedContextFamily} {R S T E : Scheme.{u}ᵒᵖ}

/-- Equal coefficient arrows act by the same fixed functor between the prescribed structures. -/
theorem fixedCoefficientBetween_congr (names : SharedNames D U K) {b c : R ⟶ S}
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    (p : b = c) (h : Copying.restrictStructure b.unop A = B)
    (k : Copying.restrictStructure c.unop A = B) :
    fixedCoefficientBetween D names b h = fixedCoefficientBetween D names c k := by
  cases p
  rfl

/-- The two parenthesizations of three actual scalar changes have the same whole comparison. -/
theorem fixedCoefficientComposition_assoc (names : SharedNames D U K)
    (b : R ⟶ S) (c : S ⟶ T) (d : T ⟶ E)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    {C : SheafStructure K (Scheme.zariskiTopology.over T.unop)}
    {Q : SheafStructure K (Scheme.zariskiTopology.over E.unop)}
    (hb : Copying.restrictStructure b.unop A = B)
    (hc : Copying.restrictStructure c.unop B = C)
    (hd : Copying.restrictStructure d.unop C = Q) :
    let F := fixedCoefficientBetween D names b hb
    let G := fixedCoefficientBetween D names c hc
    let H := fixedCoefficientBetween D names d hd
    let hbc := fixedCoefficientData_comp b c hb hc
    let hcd := fixedCoefficientData_comp c d hc hd
    ((Functor.isoWhiskerRight (fixedCoefficientComposition D names b c hb hc) H ≪≫
        fixedCoefficientComposition D names (b ≫ c) d hbc hd) ≪≫
      eqToIso (fixedCoefficientBetween_congr D names (Category.assoc b c d)
        (fixedCoefficientData_comp (b ≫ c) d hbc hd) (fixedCoefficientData_comp b (c ≫ d) hb hcd))) =
    ((Functor.associator F G H ≪≫
        Functor.isoWhiskerLeft F (fixedCoefficientComposition D names c d hc hd)) ≪≫
      fixedCoefficientComposition D names b (c ≫ d) hb hcd) := by
  dsimp only
  apply isoHomTransport_unique
  · exact isoHomTransport_trans
      (isoHomTransport_trans
        (isoHomTransport_whiskerRight (fixedCoefficientComposition_transport D names b c hb hc) _)
        (fixedCoefficientComposition_transport D names (b ≫ c) d _ hd))
      (isoHomTransport_eqToIso _)
  · exact isoHomTransport_trans
      (isoHomTransport_trans (isoHomTransport_associator _ _ _)
        (isoHomTransport_whiskerLeft _ (fixedCoefficientComposition_transport D names c d hc hd)))
      (fixedCoefficientComposition_transport D names b (c ≫ d) hb _)

/-- The two parenthesizations select the same original context support and fixed names. -/
theorem FixedContextSupport.comp_assoc
    {small : SharedNames D U K} {middle : SharedNames D V K} {large : SharedNames D W K}
    {largest : SharedNames D Z K}
    (first : FixedContextSupport D large largest) (second : FixedContextSupport D middle large)
    (third : FixedContextSupport D small middle) :
    FixedContextSupport.comp D (FixedContextSupport.comp D first second) third =
      FixedContextSupport.comp D first (FixedContextSupport.comp D second third) := rfl

/-- The two parenthesizations of three actual context restrictions have the same whole comparison. -/
theorem fixedContextComposition_assoc
    {small : SharedNames D U K} {middle : SharedNames D V K} {large : SharedNames D W K}
    {largest : SharedNames D Z K}
    (first : FixedContextSupport D large largest) (second : FixedContextSupport D middle large)
    (third : FixedContextSupport D small middle)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) :
    let F := FixedContextSupport.functor D first data
    let G := FixedContextSupport.functor D second data
    let H := FixedContextSupport.functor D third data
    ((Functor.isoWhiskerRight (fixedContextComposition D first second data) H ≪≫
        fixedContextComposition D (FixedContextSupport.comp D first second) third data) ≪≫
      eqToIso (congrArg (fun context => FixedContextSupport.functor D context data)
        (FixedContextSupport.comp_assoc D first second third))) =
    ((Functor.associator F G H ≪≫
        Functor.isoWhiskerLeft F (fixedContextComposition D second third data)) ≪≫
      fixedContextComposition D first (FixedContextSupport.comp D second third) data) := by
  dsimp only
  apply isoHomTransport_unique
  · exact isoHomTransport_trans
      (isoHomTransport_trans
        (isoHomTransport_whiskerRight (fixedContextComposition_transport D first second data) _)
        (fixedContextComposition_transport D (FixedContextSupport.comp D first second) third data))
      (isoHomTransport_eqToIso _)
  · exact isoHomTransport_trans
      (isoHomTransport_trans (isoHomTransport_associator _ _ _)
        (isoHomTransport_whiskerLeft _ (fixedContextComposition_transport D second third data)))
      (fixedContextComposition_transport D first (FixedContextSupport.comp D second third) data)

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
