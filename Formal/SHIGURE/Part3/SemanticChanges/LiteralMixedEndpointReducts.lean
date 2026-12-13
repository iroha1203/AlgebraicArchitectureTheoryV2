import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedReducts
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPrimitiveReadout
import Formal.SHIGURE.Part1.ContextSelectedRoundtrip
import Formal.SHIGURE.Part1.NameOnlyComposition

/-! # Exact endpoint reducts of the literal mixed structure

The fixed reduct equations determine every fixed primitive. The remaining
primitive graphs, relations and domains are retained directly by the literal
assembly. Graph extensionality then recovers every partial value on its full
original domain as well as the other primitive fields.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory SharedPrimitiveNames

/-- Tuple API for the endpoint comparison: every ambient tuple of a mapped
context is obtained by reading its original positions and reindexing them. -/
private theorem mapSorts_readAssignment {S M : Type u} (sorts : S → M)
    {Y : M → Type u} {Γ : List S} (xs : Assignment Y (Γ.map sorts)) :
    (readAssignment sorts (fun _ => rfl) xs).mapSorts sorts = xs := by
  exact writeAssignment_readAssignment sorts (fun _ => rfl) xs

/-- Tuple transport cancels both context casts around the retained positions. -/
private theorem mapSorts_readAssignment_cast {S M : Type u} (sorts : S → M)
    {Y : M → Type u} {Γ : List S} {Δ : List M} (h : Γ.map sorts = Δ)
    (xs : Assignment Y Δ) :
    (h ▸ (readAssignment sorts (fun _ => rfl) (h.symm ▸ xs)).mapSorts sorts) = xs := by
  cases h
  exact mapSorts_readAssignment sorts xs

/-- Equality of structures induces heterogeneous equality of each relation
predicate, even before their carrier families have been identified. -/
private theorem relation_heq_of_eq {S : Signature.{u}} {U V : Structure S}
    (same : U = V) (r : S.Rel) : HEq (U.relation r) (V.relation r) := by
  cases same
  rfl

/-- Equality of structures induces heterogeneous equality of each complete
partial-domain predicate. -/
private theorem domain_heq_of_eq {S : Signature.{u}} {U V : Structure S}
    (same : U = V) (p : S.Partial) : HEq (U.partialDomain p) (V.partialDomain p) := by
  cases same
  rfl

/-- Equality of structures induces heterogeneous equality of primitive graphs;
for partial operations these graphs retain both domain membership and values. -/
private theorem graph_heq_of_eq {S : Signature.{u}} {U V : Structure S}
    (same : U = V) (op : Operation S) : HEq (U.Graph op) (V.Graph op) := by
  cases same
  rfl

/-- With a common carrier family, equality of reducts identifies every fixed
relation on its entire original input space. -/
theorem relation_eq_of_fixed {K S : Signature.{u}} (n : SignatureNames K S)
    (C : S.SortType → Type u) (U V : Structure S)
    (u : U.carrier = C) (v : V.carrier = C)
    (same : n.restrict U = n.restrict V) (k : K.Rel) :
    HEq (U.relation (n.onRel k)) (V.relation (n.onRel k)) := by
  cases U with
  | mk X uf ur ud up uq =>
    cases V with
    | mk Y vf vr vd vp vq =>
      cases u
      cases v
      apply heq_of_eq
      apply Set.ext
      intro xs
      let pre := readAssignment n.onSort (fun _ => rfl)
        ((n.relInputs k).symm ▸ xs : Assignment X ((K.relInputs k).map n.onSort))
      have tuple : (n.relInputs k ▸ pre.mapSorts n.onSort) = xs := by
        exact mapSorts_readAssignment_cast n.onSort _ xs
      have fields := eq_of_heq (relation_heq_of_eq same k)
      have values := congrFun fields pre
      exact ((n.restrict_relation_mem_iff (Structure.mk X uf ur ud up uq) k pre).symm.trans
        ((Iff.of_eq values).trans (n.restrict_relation_mem_iff (Structure.mk X vf vr vd vp vq) k pre))) |> fun h => by
          simpa only [tuple] using h

/-- With a common carrier family, equality of reducts identifies every fixed
partial domain without an inhabitation or finiteness assumption. -/
theorem domain_eq_of_fixed {K S : Signature.{u}} (n : SignatureNames K S)
    (C : S.SortType → Type u) (U V : Structure S)
    (u : U.carrier = C) (v : V.carrier = C)
    (same : n.restrict U = n.restrict V) (k : K.Partial) :
    HEq (U.partialDomain (n.onPartial k)) (V.partialDomain (n.onPartial k)) := by
  cases U with
  | mk X uf ur ud up uq =>
    cases V with
    | mk Y vf vr vd vp vq =>
      cases u
      cases v
      apply heq_of_eq
      apply Set.ext
      intro xs
      let h : (K.partialArity k).inputs.map n.onSort =
          (S.partialArity (n.onPartial k)).inputs := congrArg Arity.inputs (n.partialArity k)
      let pre := readAssignment n.onSort (fun _ => rfl)
        (h.symm ▸ xs : Assignment X ((K.partialArity k).inputs.map n.onSort))
      have tuple : (h ▸ pre.mapSorts n.onSort) = xs := by
        exact mapSorts_readAssignment_cast n.onSort _ xs
      have fields := eq_of_heq (domain_heq_of_eq same k)
      have values := congrFun fields pre
      have result := (n.restrict_partialDomain_mem_iff (Structure.mk X uf ur ud up uq) k pre).symm.trans
        ((Iff.of_eq values).trans (n.restrict_partialDomain_mem_iff (Structure.mk X vf vr vd vp vq) k pre))
      simpa only [tuple] using result

/-- With a common carrier family, equality of reducts identifies every fixed
primitive graph, retaining the whole graph of each partial operation. -/
theorem graph_eq_of_fixed {K S : Signature.{u}} (n : SignatureNames K S)
    (C : S.SortType → Type u) (U V : Structure S)
    (u : U.carrier = C) (v : V.carrier = C)
    (same : n.restrict U = n.restrict V) (op : Operation K) :
    HEq (U.Graph (n.operation op)) (V.Graph (n.operation op)) := by
  cases U with
  | mk X uf ur ud up uq =>
    cases V with
    | mk Y vf vr vd vp vq =>
      cases u
      cases v
      apply heq_of_eq
      funext xs y
      apply propext
      let h : op.arity.inputs.map n.onSort = (n.operation op).arity.inputs :=
        congrArg Arity.inputs (n.operationArity op)
      let o : n.onSort op.arity.output = (n.operation op).arity.output :=
        congrArg Arity.output (n.operationArity op)
      let pre := readAssignment n.onSort (fun _ => rfl)
        (h.symm ▸ xs : Assignment X (op.arity.inputs.map n.onSort))
      let value := cast (congrArg X o.symm) y
      have tuple : (h ▸ pre.mapSorts n.onSort) = xs := by
        exact mapSorts_readAssignment_cast n.onSort _ xs
      have output : cast (congrArg X o) value = y := by
        simp only [value, cast_cast, cast_eq]
      have fields := eq_of_heq (graph_heq_of_eq same op)
      have values := congrFun (congrFun fields pre) value
      have result := (n.restrict_graph_iff (Structure.mk X uf ur ud up uq) op pre value).symm.trans
        ((Iff.of_eq values).trans (n.restrict_graph_iff (Structure.mk X vf vr vd vp vq) op pre value))
      simpa only [tuple, output] using result

/-- General endpoint extensionality: the fixed reduct and the complete
nonfixed primitive predicates determine all original structure fields. -/
private theorem eq_of_fixed_and_nonfixed {K S : Signature.{u}} (n : SignatureNames K S)
    (U V : Structure S) (carriers : U.carrier = V.carrier)
    (fixed : n.restrict U = n.restrict V)
    (relations : ∀ r, r ∉ Set.range n.onRel → HEq (U.relation r) (V.relation r))
    (domains : ∀ p, p ∉ Set.range n.onPartial → HEq (U.partialDomain p) (V.partialDomain p))
    (totals : ∀ t, t ∉ Set.range n.onTotal → HEq (U.Graph (.total t)) (V.Graph (.total t)))
    (partials : ∀ p, p ∉ Set.range n.onPartial → HEq (U.Graph (.partialOp p)) (V.Graph (.partialOp p)))
    (quantities : ∀ q, q ∉ Set.range n.onQuantity → HEq (U.Graph (.quantity q)) (V.Graph (.quantity q))) :
    U = V := by
  classical
  have rels : ∀ r, HEq (U.relation r) (V.relation r) := by
    intro r
    by_cases hr : r ∈ Set.range n.onRel
    · obtain ⟨k, rfl⟩ := hr
      exact relation_eq_of_fixed n V.carrier U V carriers rfl fixed k
    · exact relations r hr
  have doms : ∀ p, HEq (U.partialDomain p) (V.partialDomain p) := by
    intro p
    by_cases hp : p ∈ Set.range n.onPartial
    · obtain ⟨k, rfl⟩ := hp
      exact domain_eq_of_fixed n V.carrier U V carriers rfl fixed k
    · exact domains p hp
  have graphs : ∀ op, HEq (U.Graph op) (V.Graph op) := by
    intro op
    cases op with
    | total t =>
      by_cases ht : t ∈ Set.range n.onTotal
      · obtain ⟨k, rfl⟩ := ht
        exact graph_eq_of_fixed n V.carrier U V carriers rfl fixed (.total k)
      · exact totals t ht
    | partialOp p =>
      by_cases hp : p ∈ Set.range n.onPartial
      · obtain ⟨k, rfl⟩ := hp
        exact graph_eq_of_fixed n V.carrier U V carriers rfl fixed (.partialOp k)
      · exact partials p hp
    | quantity q =>
      by_cases hq : q ∈ Set.range n.onQuantity
      · obtain ⟨k, rfl⟩ := hq
        exact graph_eq_of_fixed n V.carrier U V carriers rfl fixed (.quantity k)
      · exact quantities q hq
  cases U with
  | mk X uf ur ud up uq =>
    cases V with
    | mk Y vf vr vd vp vq =>
      cases carriers
      apply Structure.eq_of_graphs (A := Structure.mk X uf ur ud up uq)
        (B := Structure.mk X vf vr vd vp vq) rfl
      · intro r xs
        exact Iff.of_eq (congrFun (eq_of_heq (rels r)) xs)
      · intro p xs
        exact Iff.of_eq (congrFun (eq_of_heq (doms p)) xs)
      · intro op xs y
        exact Iff.of_eq (congrFun (congrFun (eq_of_heq (graphs op)) xs) y)

/-- Readback API: an equality of carrier families turns complete relation
membership readout into heterogeneous equality of the relation predicates. -/
private theorem predicate_heq_of_readback {S : Type u} {X Y : S → Type u}
    (same : ∀ s, X s = Y s) {Γ : List S}
    (R : Set (Assignment X Γ)) (T : Set (Assignment Y Γ))
    (readback : ∀ xs : Assignment Y Γ,
      xs.map (fun s => cast (same s).symm) ∈ R ↔ xs ∈ T) : HEq R T := by
  have families : X = Y := funext same
  cases families
  apply heq_of_eq
  apply Set.ext
  intro xs
  exact readback xs

/-- Readback API: carrier casts of whole primitive graphs give equality of
the graph predicates after carrier identification. -/
private theorem binary_predicate_heq_of_readback {S : Type u} {X Y : S → Type u}
    (same : ∀ s, X s = Y s) {Γ : List S} {s : S}
    (R : Assignment X Γ → X s → Prop) (T : Assignment Y Γ → Y s → Prop)
    (readback : ∀ (xs : Assignment Y Γ) (y : Y s),
      R (xs.map (fun t => cast (same t).symm)) (cast (same s).symm y) ↔ T xs y) :
    HEq R T := by
  have families : X = Y := funext same
  cases families
  apply heq_of_eq
  funext xs y
  exact propext (readback xs y)

/-- Theorem 7.6 reduct helper. Cancelling a common carrier transport reduces an output equality in
the mixed signature to the original sort. -/
private theorem cast_eq_cast_iff {X Y : Type u} (same : X = Y) (x y : X) :
    cast same x = cast same y ↔ x = y := by
  cases same
  rfl

/-- Relation readout before restriction gives the corresponding whole reduct
predicate, with all original argument coordinates retained. -/
private theorem reduct_relation_heq {S T : Signature.{u}} (n : SignatureNames S T)
    (M : Structure T) (V : Structure S)
    (same : ∀ s, M.carrier (n.onSort s) = V.carrier s) (r : S.Rel)
    (readout : ∀ xs : Assignment V.carrier (S.relInputs r),
      (n.relInputs r ▸ writeAssignment n.onSort same xs) ∈ M.relation (n.onRel r) ↔
        xs ∈ V.relation r) :
    HEq ((n.restrict M).relation r) (V.relation r) := by
  apply predicate_heq_of_readback same
  intro xs
  rw [n.restrict_relation_mem_iff]
  exact readout xs

/-- Partial-domain readout before restriction gives the whole original reduct
predicate rather than a test on selected tuples. -/
private theorem reduct_domain_heq {S T : Signature.{u}} (n : SignatureNames S T)
    (M : Structure T) (V : Structure S)
    (same : ∀ s, M.carrier (n.onSort s) = V.carrier s) (p : S.Partial)
    (readout : ∀ xs : Assignment V.carrier (S.partialArity p).inputs,
      (congrArg Arity.inputs (n.partialArity p) ▸ writeAssignment n.onSort same xs) ∈
          M.partialDomain (n.onPartial p) ↔ xs ∈ V.partialDomain p) :
    HEq ((n.restrict M).partialDomain p) (V.partialDomain p) := by
  apply predicate_heq_of_readback same
  intro xs
  rw [n.restrict_partialDomain_mem_iff]
  exact readout xs

/-- Primitive graph readout before restriction determines its whole reduct
graph, including all partial-domain inputs and their values. -/
private theorem reduct_graph_heq {S T : Signature.{u}} (n : SignatureNames S T)
    (M : Structure T) (V : Structure S)
    (same : ∀ s, M.carrier (n.onSort s) = V.carrier s) (op : Operation S)
    (readout : ∀ (xs : Assignment V.carrier op.arity.inputs) (y : V.carrier op.arity.output),
      M.Graph (n.operation op)
        (congrArg Arity.inputs (n.operationArity op) ▸ writeAssignment n.onSort same xs)
        (cast (congrArg M.carrier (congrArg Arity.output (n.operationArity op)))
          (cast (same _).symm y)) ↔ V.Graph op xs y) :
    HEq ((n.restrict M).Graph op) (V.Graph op) := by
  apply binary_predicate_heq_of_readback same
  intro xs y
  rw [n.restrict_graph_iff]
  exact readout xs y

/-- A change of primitive name transports its whole input predicate and its
context equality together, avoiding a rewrite of a dependent index alone. -/
private theorem predicate_retype_congr {I S : Type u} (C : S → Type u)
    (inputs : I → List S) (R : ∀ i, Set (Assignment C (inputs i)))
    {i j : I} (name : i = j) {Γ : List S}
    (hi : Γ = inputs i) (hj : Γ = inputs j) (xs : Assignment C Γ) :
    (hi ▸ xs) ∈ R i ↔ (hj ▸ xs) ∈ R j := by
  cases name
  rfl

/-- A change of operation name transports the complete arity, input tuple and
result value together. It applies to all three kinds of primitive graph. -/
private theorem graph_retype_congr {S : Signature.{u}} (M : Structure S)
    {op op' : Operation S} (name : op = op') (a : Arity S.SortType)
    (ha : a = op.arity) (hb : a = op'.arity)
    (xs : Assignment M.carrier a.inputs) (y : M.carrier a.output) :
    M.Graph op (congrArg Arity.inputs ha ▸ xs)
        (cast (congrArg M.carrier (congrArg Arity.output ha)) y) ↔
      M.Graph op' (congrArg Arity.inputs hb ▸ xs)
        (cast (congrArg M.carrier (congrArg Arity.output hb)) y) := by
  cases name
  rfl

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Construction 7.5: the source reduct keeps the entire original independent
structure, for every original primitive family and arbitrary raw added maps. -/
theorem left_reduct (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B) :
    (leftNames P Q f).val.restrict (assembleStructure f D A B H) = A.model.obj := by
  let M := assembleStructure f D A B H
  let n := (leftNames P Q f).val
  have fixed : P.names.val.restrict (n.restrict M) = P.names.val.restrict A.model.obj := by
    rw [← SignatureNames.restrict_comp, left_fixed_names, shared_reduct, A.fixed]
  apply eq_of_fixed_and_nonfixed P.names.val (n.restrict M) A.model.obj
    (funext (left_carrier D A B)) fixed
  · intro r hr
    have hn : left P.names.val.onRel Q.names.val.onRel r =
        Sum.inr (Sum.inl (⟨r, hr⟩ : Nonfixed P.names.val.onRel)) :=
      left_nonfixed P.names.val.onRel Q.names.val.onRel ⟨r, hr⟩
    apply reduct_relation_heq n M A.model.obj (left_carrier D A B) r
    intro xs
    exact (predicate_retype_congr M.carrier (signature P Q f).relInputs M.relation
      hn (n.relInputs r) rfl (writeAssignment (leftSort P Q) (left_carrier D A B) xs)).trans
        (assembleStructure_left_relation_readout f D A B H ⟨r, hr⟩ xs)
  · intro p hp
    have hn : left P.names.val.onPartial Q.names.val.onPartial p =
        Sum.inr (Sum.inl (⟨p, hp⟩ : Nonfixed P.names.val.onPartial)) :=
      left_nonfixed P.names.val.onPartial Q.names.val.onPartial ⟨p, hp⟩
    apply reduct_domain_heq n M A.model.obj (left_carrier D A B) p
    intro xs
    exact (predicate_retype_congr M.carrier
      (fun p => ((signature P Q f).partialArity p).inputs) M.partialDomain
      hn (congrArg Arity.inputs (n.partialArity p)) rfl
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs)).trans
        (assembleStructure_left_partialDomain_readout f D A B H ⟨p, hp⟩ xs)
  · intro t ht
    have hn : left P.names.val.onTotal Q.names.val.onTotal t =
        Sum.inr (Sum.inl (⟨t, ht⟩ : Nonfixed P.names.val.onTotal)) :=
      left_nonfixed P.names.val.onTotal Q.names.val.onTotal ⟨t, ht⟩
    apply reduct_graph_heq n M A.model.obj (left_carrier D A B) (.total t)
    intro xs y
    have hop : n.operation (.total t) = Operation.total (Sum.inl (Sum.inr (Sum.inl (⟨t, ht⟩ : Nonfixed P.names.val.onTotal)))) :=
      congrArg Operation.total (congrArg Sum.inl hn)
    refine (graph_retype_congr M hop
      (mapArity (leftSort P Q) (P.theory.signature.totalArity t))
      (n.operationArity (.total t)) rfl
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs)
      (cast (left_carrier D A B _).symm y)).trans ?_
    rw [Structure.graph_total_iff, Structure.graph_total_iff]
    change cast (left_carrier D A B _).symm
        (A.model.obj.total t
          (readAssignment (leftSort P Q) (left_carrier D A B)
            (writeAssignment (leftSort P Q) (left_carrier D A B) xs))) =
      cast (left_carrier D A B _).symm y ↔ _
    rw [readAssignment_writeAssignment, cast_eq_cast_iff]
  · intro p hp
    have hn : left P.names.val.onPartial Q.names.val.onPartial p =
        Sum.inr (Sum.inl (⟨p, hp⟩ : Nonfixed P.names.val.onPartial)) :=
      left_nonfixed P.names.val.onPartial Q.names.val.onPartial ⟨p, hp⟩
    apply reduct_graph_heq n M A.model.obj (left_carrier D A B) (.partialOp p)
    intro xs y
    have hop : n.operation (.partialOp p) = Operation.partialOp (Sum.inr (Sum.inl (⟨p, hp⟩ : Nonfixed P.names.val.onPartial))) :=
      congrArg Operation.partialOp hn
    refine (graph_retype_congr M hop
      (mapArity (leftSort P Q) (P.theory.signature.partialArity p))
      (n.operationArity (.partialOp p)) rfl
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs)
      (cast (left_carrier D A B _).symm y)).trans ?_
    rw [Structure.graph_partial_iff, Structure.graph_partial_iff]
    change (∃ hx : readAssignment (leftSort P Q) (left_carrier D A B)
        (writeAssignment (leftSort P Q) (left_carrier D A B) xs) ∈ A.model.obj.partialDomain p,
      cast (left_carrier D A B _).symm
          (A.model.obj.partialValue p ⟨_, hx⟩) = cast (left_carrier D A B _).symm y) ↔ _
    rw [readAssignment_writeAssignment]
    simp only [cast_eq_cast_iff]
  · intro q hq
    have hn : left P.names.val.onQuantity Q.names.val.onQuantity q =
        Sum.inr (Sum.inl (⟨q, hq⟩ : Nonfixed P.names.val.onQuantity)) :=
      left_nonfixed P.names.val.onQuantity Q.names.val.onQuantity ⟨q, hq⟩
    apply reduct_graph_heq n M A.model.obj (left_carrier D A B) (.quantity q)
    intro xs y
    have hop : n.operation (.quantity q) = Operation.quantity (Sum.inr (Sum.inl (⟨q, hq⟩ : Nonfixed P.names.val.onQuantity))) :=
      congrArg Operation.quantity hn
    refine (graph_retype_congr M hop
      (mapArity (leftSort P Q) (P.theory.signature.quantityArity q))
      (n.operationArity (.quantity q)) rfl
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs)
      (cast (left_carrier D A B _).symm y)).trans ?_
    rw [Structure.graph_quantity_iff, Structure.graph_quantity_iff]
    change cast (left_carrier D A B _).symm
        (A.model.obj.quantity q
          (readAssignment (leftSort P Q) (left_carrier D A B)
            (writeAssignment (leftSort P Q) (left_carrier D A B) xs))) =
      cast (left_carrier D A B _).symm y ↔ _
    rw [readAssignment_writeAssignment, cast_eq_cast_iff]

/-- Construction 7.5: the target reduct keeps the complete independently
supplied target structure, including its full original partial values. -/
theorem right_reduct (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B) :
    (rightNames P Q f).val.restrict (assembleStructure f D A B H) = B.model.obj := by
  let M := assembleStructure f D A B H
  let n := (rightNames P Q f).val
  have fixed : Q.names.val.restrict (n.restrict M) = Q.names.val.restrict B.model.obj := by
    rw [← SignatureNames.restrict_comp, right_fixed_names, shared_reduct, B.fixed]
  apply eq_of_fixed_and_nonfixed Q.names.val (n.restrict M) B.model.obj
    (funext (right_carrier D A B)) fixed
  · intro r hr
    have hn : right P.names.val.onRel Q.names.val.onRel r =
        Sum.inr (Sum.inr (⟨r, hr⟩ : Nonfixed Q.names.val.onRel)) :=
      right_nonfixed P.names.val.onRel Q.names.val.onRel ⟨r, hr⟩
    apply reduct_relation_heq n M B.model.obj (right_carrier D A B) r
    intro xs
    exact (predicate_retype_congr M.carrier (signature P Q f).relInputs M.relation
      hn (n.relInputs r) rfl (writeAssignment (rightSort P Q) (right_carrier D A B) xs)).trans
        (assembleStructure_right_relation_readout f D A B H ⟨r, hr⟩ xs)
  · intro p hp
    have hn : right P.names.val.onPartial Q.names.val.onPartial p =
        Sum.inr (Sum.inr (⟨p, hp⟩ : Nonfixed Q.names.val.onPartial)) :=
      right_nonfixed P.names.val.onPartial Q.names.val.onPartial ⟨p, hp⟩
    apply reduct_domain_heq n M B.model.obj (right_carrier D A B) p
    intro xs
    exact (predicate_retype_congr M.carrier
      (fun p => ((signature P Q f).partialArity p).inputs) M.partialDomain
      hn (congrArg Arity.inputs (n.partialArity p)) rfl
      (writeAssignment (rightSort P Q) (right_carrier D A B) xs)).trans
        (assembleStructure_right_partialDomain_readout f D A B H ⟨p, hp⟩ xs)
  · intro t ht
    have hn : right P.names.val.onTotal Q.names.val.onTotal t =
        Sum.inr (Sum.inr (⟨t, ht⟩ : Nonfixed Q.names.val.onTotal)) :=
      right_nonfixed P.names.val.onTotal Q.names.val.onTotal ⟨t, ht⟩
    apply reduct_graph_heq n M B.model.obj (right_carrier D A B) (.total t)
    intro xs y
    have hop : n.operation (.total t) = Operation.total (Sum.inl (Sum.inr (Sum.inr (⟨t, ht⟩ : Nonfixed Q.names.val.onTotal)))) :=
      congrArg Operation.total (congrArg Sum.inl hn)
    refine (graph_retype_congr M hop
      (mapArity (rightSort P Q) (Q.theory.signature.totalArity t))
      (n.operationArity (.total t)) rfl
      (writeAssignment (rightSort P Q) (right_carrier D A B) xs)
      (cast (right_carrier D A B _).symm y)).trans ?_
    rw [Structure.graph_total_iff, Structure.graph_total_iff]
    change cast (right_carrier D A B _).symm
        (B.model.obj.total t
          (readAssignment (rightSort P Q) (right_carrier D A B)
            (writeAssignment (rightSort P Q) (right_carrier D A B) xs))) =
      cast (right_carrier D A B _).symm y ↔ _
    rw [readAssignment_writeAssignment, cast_eq_cast_iff]
  · intro p hp
    have hn : right P.names.val.onPartial Q.names.val.onPartial p =
        Sum.inr (Sum.inr (⟨p, hp⟩ : Nonfixed Q.names.val.onPartial)) :=
      right_nonfixed P.names.val.onPartial Q.names.val.onPartial ⟨p, hp⟩
    apply reduct_graph_heq n M B.model.obj (right_carrier D A B) (.partialOp p)
    intro xs y
    have hop : n.operation (.partialOp p) = Operation.partialOp (Sum.inr (Sum.inr (⟨p, hp⟩ : Nonfixed Q.names.val.onPartial))) :=
      congrArg Operation.partialOp hn
    refine (graph_retype_congr M hop
      (mapArity (rightSort P Q) (Q.theory.signature.partialArity p))
      (n.operationArity (.partialOp p)) rfl
      (writeAssignment (rightSort P Q) (right_carrier D A B) xs)
      (cast (right_carrier D A B _).symm y)).trans ?_
    rw [Structure.graph_partial_iff, Structure.graph_partial_iff]
    change (∃ hx : readAssignment (rightSort P Q) (right_carrier D A B)
        (writeAssignment (rightSort P Q) (right_carrier D A B) xs) ∈ B.model.obj.partialDomain p,
      cast (right_carrier D A B _).symm
          (B.model.obj.partialValue p ⟨_, hx⟩) = cast (right_carrier D A B _).symm y) ↔ _
    rw [readAssignment_writeAssignment]
    simp only [cast_eq_cast_iff]
  · intro q hq
    have hn : right P.names.val.onQuantity Q.names.val.onQuantity q =
        Sum.inr (Sum.inr (⟨q, hq⟩ : Nonfixed Q.names.val.onQuantity)) :=
      right_nonfixed P.names.val.onQuantity Q.names.val.onQuantity ⟨q, hq⟩
    apply reduct_graph_heq n M B.model.obj (right_carrier D A B) (.quantity q)
    intro xs y
    have hop : n.operation (.quantity q) = Operation.quantity (Sum.inr (Sum.inr (⟨q, hq⟩ : Nonfixed Q.names.val.onQuantity))) :=
      congrArg Operation.quantity hn
    refine (graph_retype_congr M hop
      (mapArity (rightSort P Q) (Q.theory.signature.quantityArity q))
      (n.operationArity (.quantity q)) rfl
      (writeAssignment (rightSort P Q) (right_carrier D A B) xs)
      (cast (right_carrier D A B _).symm y)).trans ?_
    rw [Structure.graph_quantity_iff, Structure.graph_quantity_iff]
    change cast (right_carrier D A B _).symm
        (B.model.obj.quantity q
          (readAssignment (rightSort P Q) (right_carrier D A B)
            (writeAssignment (rightSort P Q) (right_carrier D A B) xs))) =
      cast (right_carrier D A B _).symm y ↔ _
    rw [readAssignment_writeAssignment, cast_eq_cast_iff]

end SHIGURE.SemanticChanges.LiteralMixed
