import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointReducts

/-! # Extensionality for arbitrary literal mixed structures

Construction 7.5 and Theorem 7.6 recover each mixed structure from its two
complete endpoint reducts and its additional map functions. This module
proves the structure-level uniqueness statement for arbitrary interpretations
of the literal mixed signature, using the existing typed reduct and graph APIs.
The carrier equality is the identification needed to compare their fields;
the reduct and map equalities are the readback data of Construction 7.5.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory SharedPrimitiveNames

/-- Theorem 7.6 extensionality helper. Identifying carriers turns agreement of total operations into
graph agreement for the added map symbols. -/
private theorem total_graph_heq_of_total_heq {S : Signature.{u}}
    (U V : Structure S) (carriers : U.carrier = V.carrier) (t : S.Total)
    (same : HEq (U.total t) (V.total t)) :
    HEq (U.Graph (.total t)) (V.Graph (.total t)) := by
  cases U with
  | mk X uf ur ud up uq =>
    cases V with
    | mk Y vf vr vd vp vq =>
      cases carriers
      have values : uf t = vf t := eq_of_heq same
      apply heq_of_eq
      funext xs y
      apply propext
      rw [Structure.graph_total_iff, Structure.graph_total_iff]
      exact Iff.of_eq (congrArg (fun g => g xs = y) values)

/-- Theorem 7.6 reconstruction helper. After aligning carriers, primitive predicate and graph
comparisons supply the inputs to structure extensionality. -/
private theorem eq_of_primitive_heqs {S : Signature.{u}}
    (U V : Structure S) (carriers : U.carrier = V.carrier)
    (relations : ∀ r, HEq (U.relation r) (V.relation r))
    (domains : ∀ p, HEq (U.partialDomain p) (V.partialDomain p))
    (graphs : ∀ op, HEq (U.Graph op) (V.Graph op)) : U = V := by
  cases U with
  | mk X uf ur ud up uq =>
    cases V with
    | mk Y vf vr vd vp vq =>
      cases carriers
      apply Structure.eq_of_graphs (A := Structure.mk X uf ur ud up uq)
        (B := Structure.mk X vf vr vd vp vq) rfl
      · intro r xs
        exact Iff.of_eq (congrFun (eq_of_heq (relations r)) xs)
      · intro p xs
        exact Iff.of_eq (congrFun (eq_of_heq (domains p)) xs)
      · intro op xs y
        exact Iff.of_eq (congrFun (congrFun (eq_of_heq (graphs op)) xs) y)

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Construction 7.5 relation case. Each relation belongs to a source, target or shared reduct,
whose equality supplies the corresponding predicate comparison. -/
private theorem relations_heq_of_endpoint_reducts
    (f : P ⟶ Q) (U V : Structure (signature P Q f))
    (carriers : U.carrier = V.carrier)
    (left : (leftNames P Q f).val.restrict U = (leftNames P Q f).val.restrict V)
    (right : (rightNames P Q f).val.restrict U = (rightNames P Q f).val.restrict V)
    (shared : (sharedNames P Q f).val.restrict U = (sharedNames P Q f).val.restrict V)
    (r : (signature P Q f).Rel) : HEq (U.relation r) (V.relation r) := by
  rcases r with k | (b | c)
  · exact relation_eq_of_fixed (sharedNames P Q f).val V.carrier U V
      carriers rfl shared k
  · have name : (leftNames P Q f).val.onRel b.val = .inr (.inl b) :=
      left_nonfixed P.names.val.onRel Q.names.val.onRel b
    exact Eq.mp (congrArg (fun r => HEq (U.relation r) (V.relation r)) name)
      (relation_eq_of_fixed (leftNames P Q f).val V.carrier U V
        carriers rfl left b.val)
  · have name : (rightNames P Q f).val.onRel c.val = .inr (.inr c) :=
      right_nonfixed P.names.val.onRel Q.names.val.onRel c
    exact Eq.mp (congrArg (fun r => HEq (U.relation r) (V.relation r)) name)
      (relation_eq_of_fixed (rightNames P Q f).val V.carrier U V
        carriers rfl right c.val)

/-- Construction 7.5 domain case. The three reduct equalities determine every partial domain on the
aligned carriers before comparing values. -/
private theorem domains_heq_of_endpoint_reducts
    (f : P ⟶ Q) (U V : Structure (signature P Q f))
    (carriers : U.carrier = V.carrier)
    (left : (leftNames P Q f).val.restrict U = (leftNames P Q f).val.restrict V)
    (right : (rightNames P Q f).val.restrict U = (rightNames P Q f).val.restrict V)
    (shared : (sharedNames P Q f).val.restrict U = (sharedNames P Q f).val.restrict V)
    (r : (signature P Q f).Partial) : HEq (U.partialDomain r) (V.partialDomain r) := by
  rcases r with k | (b | c)
  · exact domain_eq_of_fixed (sharedNames P Q f).val V.carrier U V
      carriers rfl shared k
  · have name : (leftNames P Q f).val.onPartial b.val = .inr (.inl b) :=
      left_nonfixed P.names.val.onPartial Q.names.val.onPartial b
    exact Eq.mp (congrArg (fun r => HEq (U.partialDomain r) (V.partialDomain r)) name)
      (domain_eq_of_fixed (leftNames P Q f).val V.carrier U V
        carriers rfl left b.val)
  · have name : (rightNames P Q f).val.onPartial c.val = .inr (.inr c) :=
      right_nonfixed P.names.val.onPartial Q.names.val.onPartial c
    exact Eq.mp (congrArg (fun r => HEq (U.partialDomain r) (V.partialDomain r)) name)
      (domain_eq_of_fixed (rightNames P Q f).val V.carrier U V
        carriers rfl right c.val)

/-- Construction 7.5 total case. Reduct equality determines the graphs of the original operations,
leaving the added state maps to be checked separately. -/
private theorem original_total_graph_heq_of_endpoint_reducts
    (f : P ⟶ Q) (U V : Structure (signature P Q f))
    (carriers : U.carrier = V.carrier)
    (left : (leftNames P Q f).val.restrict U = (leftNames P Q f).val.restrict V)
    (right : (rightNames P Q f).val.restrict U = (rightNames P Q f).val.restrict V)
    (shared : (sharedNames P Q f).val.restrict U = (sharedNames P Q f).val.restrict V)
    (r : OriginalTotal P Q) : HEq (U.Graph (.total (.inl r))) (V.Graph (.total (.inl r))) := by
  rcases r with k | (b | c)
  · exact graph_eq_of_fixed (sharedNames P Q f).val V.carrier U V
      carriers rfl shared (.total k)
  · have name : (leftNames P Q f).val.operation (.total b.val) =
        .total (.inl (.inr (.inl b))) :=
      congrArg Operation.total (congrArg Sum.inl (left_nonfixed P.names.val.onTotal Q.names.val.onTotal b))
    exact Eq.mp (congrArg (fun r => HEq (U.Graph r) (V.Graph r)) name)
      (graph_eq_of_fixed (leftNames P Q f).val V.carrier U V
        carriers rfl left (.total b.val))
  · have name : (rightNames P Q f).val.operation (.total c.val) =
        .total (.inl (.inr (.inr c))) :=
      congrArg Operation.total (congrArg Sum.inl (right_nonfixed P.names.val.onTotal Q.names.val.onTotal c))
    exact Eq.mp (congrArg (fun r => HEq (U.Graph r) (V.Graph r)) name)
      (graph_eq_of_fixed (rightNames P Q f).val V.carrier U V
        carriers rfl right (.total c.val))

/-- Construction 7.5 partial case. Reading the appropriate reduct graph compares outputs on defined
inputs without choosing default values. -/
private theorem partial_graph_heq_of_endpoint_reducts
    (f : P ⟶ Q) (U V : Structure (signature P Q f))
    (carriers : U.carrier = V.carrier)
    (left : (leftNames P Q f).val.restrict U = (leftNames P Q f).val.restrict V)
    (right : (rightNames P Q f).val.restrict U = (rightNames P Q f).val.restrict V)
    (shared : (sharedNames P Q f).val.restrict U = (sharedNames P Q f).val.restrict V)
    (r : (signature P Q f).Partial) : HEq (U.Graph (.partialOp r)) (V.Graph (.partialOp r)) := by
  rcases r with k | (b | c)
  · exact graph_eq_of_fixed (sharedNames P Q f).val V.carrier U V
      carriers rfl shared (.partialOp k)
  · have name : (leftNames P Q f).val.operation (.partialOp b.val) =
        .partialOp (.inr (.inl b)) :=
      congrArg Operation.partialOp (left_nonfixed P.names.val.onPartial Q.names.val.onPartial b)
    exact Eq.mp (congrArg (fun r => HEq (U.Graph r) (V.Graph r)) name)
      (graph_eq_of_fixed (leftNames P Q f).val V.carrier U V
        carriers rfl left (.partialOp b.val))
  · have name : (rightNames P Q f).val.operation (.partialOp c.val) =
        .partialOp (.inr (.inr c)) :=
      congrArg Operation.partialOp (right_nonfixed P.names.val.onPartial Q.names.val.onPartial c)
    exact Eq.mp (congrArg (fun r => HEq (U.Graph r) (V.Graph r)) name)
      (graph_eq_of_fixed (rightNames P Q f).val V.carrier U V
        carriers rfl right (.partialOp c.val))

/-- Construction 7.5 quantity case. The endpoint and shared reducts supply graph comparisons even
when the result belongs to a shared value sort. -/
private theorem quantity_graph_heq_of_endpoint_reducts
    (f : P ⟶ Q) (U V : Structure (signature P Q f))
    (carriers : U.carrier = V.carrier)
    (left : (leftNames P Q f).val.restrict U = (leftNames P Q f).val.restrict V)
    (right : (rightNames P Q f).val.restrict U = (rightNames P Q f).val.restrict V)
    (shared : (sharedNames P Q f).val.restrict U = (sharedNames P Q f).val.restrict V)
    (r : (signature P Q f).Quantity) : HEq (U.Graph (.quantity r)) (V.Graph (.quantity r)) := by
  rcases r with k | (b | c)
  · exact graph_eq_of_fixed (sharedNames P Q f).val V.carrier U V
      carriers rfl shared (.quantity k)
  · have name : (leftNames P Q f).val.operation (.quantity b.val) =
        .quantity (.inr (.inl b)) :=
      congrArg Operation.quantity (left_nonfixed P.names.val.onQuantity Q.names.val.onQuantity b)
    exact Eq.mp (congrArg (fun r => HEq (U.Graph r) (V.Graph r)) name)
      (graph_eq_of_fixed (leftNames P Q f).val V.carrier U V
        carriers rfl left (.quantity b.val))
  · have name : (rightNames P Q f).val.operation (.quantity c.val) =
        .quantity (.inr (.inr c)) :=
      congrArg Operation.quantity (right_nonfixed P.names.val.onQuantity Q.names.val.onQuantity c)
    exact Eq.mp (congrArg (fun r => HEq (U.Graph r) (V.Graph r)) name)
      (graph_eq_of_fixed (rightNames P Q f).val V.carrier U V
        carriers rfl right (.quantity c.val))

/-- Construction 7.5 uniqueness API used by Theorem 7.6: arbitrary mixed
structures with identified carriers, equal complete endpoint reducts, and the
same additional map functions are equal. The hypotheses are precisely the
carrier identification and readback data; all original primitive fields are
recovered through typed restriction and complete graph extensionality. -/
theorem eq_of_endpoint_reducts_and_maps
    (f : P ⟶ Q) (U V : Structure (signature P Q f))
    (carriers : U.carrier = V.carrier)
    (left : (leftNames P Q f).val.restrict U = (leftNames P Q f).val.restrict V)
    (right : (rightNames P Q f).val.restrict U = (rightNames P Q f).val.restrict V)
    (maps : ∀ s : VariableSort P, HEq (U.total (.inr s)) (V.total (.inr s))) :
    U = V := by
  have shared : (sharedNames P Q f).val.restrict U =
      (sharedNames P Q f).val.restrict V := by
    calc
      (sharedNames P Q f).val.restrict U =
          P.names.val.restrict ((leftNames P Q f).val.restrict U) := by
        rw [← left_fixed_names P Q f, SignatureNames.restrict_comp]
      _ = P.names.val.restrict ((leftNames P Q f).val.restrict V) :=
        congrArg (fun M => P.names.val.restrict M) left
      _ = (sharedNames P Q f).val.restrict V := by
        rw [← left_fixed_names P Q f, SignatureNames.restrict_comp]
  apply eq_of_primitive_heqs U V carriers
  · exact relations_heq_of_endpoint_reducts f U V carriers left right shared
  · exact domains_heq_of_endpoint_reducts f U V carriers left right shared
  · intro op
    cases op with
    | total t =>
      cases t with
      | inl r =>
        exact original_total_graph_heq_of_endpoint_reducts f U V carriers left right shared r
      | inr s => exact total_graph_heq_of_total_heq U V carriers (.inr s) (maps s)
    | partialOp p =>
      exact partial_graph_heq_of_endpoint_reducts f U V carriers left right shared p
    | quantity q =>
      exact quantity_graph_heq_of_endpoint_reducts f U V carriers left right shared q

end SHIGURE.SemanticChanges.LiteralMixed
