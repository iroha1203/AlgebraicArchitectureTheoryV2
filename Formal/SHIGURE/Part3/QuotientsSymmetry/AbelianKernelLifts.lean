import Mathlib.Combinatorics.Quiver.Path
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.AddTorsor.Defs

/-! # Chapter 9.7. Corrections on typed paths in an abelian-kernel extension

## Implementation notes

The chapter indexes cochains by the original edge names. The endpoint maps recover
the corresponding mathlib quiver, so two distinct names with the same endpoints
remain distinct arrows. All words are mathlib paths in that quiver.
-/

namespace SHIGURE.AbelianKernelLifts

noncomputable section
universe u v w x y z
variable {A : Type u} {E : Type v} {H : Type w}
  [AddCommGroup A] [Group E] [Group H]

/-- Theorem 9.23 indexes corrections by edge name so parallel edges can receive independent kernel
values. -/
structure Graph where
  /-- Sort of vertices. -/
  Vertex : Type x
  /-- Names of the directed edges, including parallel edges. -/
  Edge : Type y
  /-- Initial vertex of a named edge. -/
  src : Edge → Vertex
  /-- Terminal vertex of a named edge. -/
  dst : Edge → Vertex

/-- The fiber of the endpoint map is the arrow type of the associated quiver. -/
def Graph.toQuiver (G : Graph.{x,y}) : Quiver.{y} G.Vertex where
  Hom v w := { e : G.Edge // G.src e = v ∧ G.dst e = w }

attribute [local instance] Graph.toQuiver

/-- Composable words are mathlib paths in the quiver of named edges. -/
abbrev Path (G : Graph) := @Quiver.Path G.Vertex G.toQuiver

/-- Append a named edge to a path ending at its source. -/
def appendEdge (G : Graph) (e : G.Edge) {v : G.Vertex} (p : Path G v (G.src e)) :
    Path G v (G.dst e) := p.cons ⟨e, rfl, rfl⟩

/-- Product in traversal order: the last edge acts on the left. -/
def word {G : Graph} {M : Type*} [Monoid M] (a : G.Edge → M) {v : G.Vertex} :
    {w : G.Vertex} → Path G v w → M
  | _, .nil => 1
  | _, .cons p e => a e.1 * word a p

/-- The empty product rule in Theorem 9.23 simplifies path Laws with an empty side for any monoid of
edge values. -/
@[simp] theorem word_nil {G : Graph} {M : Type*} [Monoid M]
    (a : G.Edge → M) (v : G.Vertex) : word a (Quiver.Path.nil (a := v)) = 1 := rfl

/-- Appending a named edge multiplies its value on the left. -/
@[simp] theorem word_appendEdge {G : Graph} {M : Type*} [Monoid M]
    (a : G.Edge → M) (e : G.Edge) {v : G.Vertex} (p : Path G v (G.src e)) :
    word a (appendEdge G e p) = a e * word a p := rfl

/-- A family of equations between parallel quiver paths, allowing empty words. -/
structure Laws (G : Graph.{x,y}) where
  /-- Names of the primitive path equations. -/
  Rel : Type z
  /-- Common initial vertex of the two words. -/
  src : Rel → G.Vertex
  /-- Common terminal vertex of the two words. -/
  dst : Rel → G.Vertex
  /-- Left word of a primitive equation. -/
  lhs : (f : Rel) → Path G (src f) (dst f)
  /-- Right word of a primitive equation. -/
  rhs : (f : Rel) → Path G (src f) (dst f)

variable {G : Graph} (L : Laws G) (S : GroupExtension (Multiplicative A) E H)

/-- Conjugation of the additive kernel by the actual edge value. -/
def act (a : E) : A →+ A :=
  { toFun := fun k => (S.conjAct a (Multiplicative.ofAdd k)).toAdd
    map_zero' := (S.conjAct a).map_one
    map_add' := fun x y => (S.conjAct a).map_mul (.ofAdd x) (.ofAdd y) }

/-- Include an additive kernel coordinate in the multiplicative extension. -/
private abbrev incl (a : A) : E := S.inl (.ofAdd a)

/-- Exactness identifies a kernel coordinate uniquely from its image in the extension. -/
private theorem incl_injective : Function.Injective (incl S) :=
  S.inl_injective.comp Multiplicative.ofAdd.injective

/-- Addition of coordinates gives the product of their images in traversal formulas. -/
private theorem incl_add (a b : A) : incl S (a+b) = incl S a * incl S b :=
  S.inl.map_mul _ _

/-- A negative coordinate embeds as the inverse used in endpoint conjugations. -/
private theorem incl_neg (a : A) : incl S (-a) = (incl S a)⁻¹ :=
  map_inv S.inl (.ofAdd a)

/-- The zero correction embeds as the neutral element of the extension. -/
private theorem incl_zero : incl S 0 = 1 := S.inl.map_one

/-- The inclusion converts kernel transport into conjugation in the extension. -/
theorem inl_act (e : E) (a : A) :
    S.inl (.ofAdd (act S e a)) = e * S.inl (.ofAdd a) * e⁻¹ :=
  S.inl_conjAct_comm

/-- Compute conjugation in the extension using the additive-coordinate inclusion. -/
private theorem incl_act (e : E) (a : A) :
    incl S (act S e a) = e * incl S a * e⁻¹ := inl_act S e a

/-- Kernel transport along the identity fixes every coordinate. -/
theorem act_one_apply (a : A) : act S 1 a = a := by
  change (S.conjAct 1 (.ofAdd a)).toAdd = a
  simp only [map_one, MulAut.one_apply]
  rfl

/-- Traversal order agrees with composition of the conjugation automorphisms. -/
theorem act_mul_apply (g h : E) (a : A) : act S (g*h) a = act S g (act S h a) := by
  change (S.conjAct (g*h) (.ofAdd a)).toAdd = _
  rw [map_mul, MulAut.mul_apply]
  rfl

/-- Exactness puts the ratio of two elements over the same visible value in the kernel image. -/
private theorem ratio_in_range {a b : E} (hab : S.rightHom a = S.rightHom b) :
    a * b⁻¹ ∈ S.inl.range := by
  rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel]

/-- Commutativity of the kernel makes transport by its own elements trivial. -/
private theorem act_inl (x : Multiplicative A) (a : A) : act S (S.inl x) a = a := by
  apply incl_injective S
  rw [incl_act]
  unfold incl
  rw [← map_mul, mul_comm x, map_mul, mul_inv_cancel_right]

/-- Theorem 9.23. Two representatives of one visible element induce the same kernel action. -/
theorem act_independent {a a' : E} (h : S.rightHom a = S.rightHom a') :
    act S a = act S a' := by
  obtain ⟨x, hx⟩ := ratio_in_range S h
  have he : a = S.inl x * a' := by rw [hx, inv_mul_cancel_right]
  ext k
  rw [he, act_mul_apply, act_inl]

/-- The correction accumulated along a path, with each earlier term conjugated by later edges. -/
def phi (a : G.Edge → E) {v : G.Vertex} : {w : G.Vertex} → Path G v w → (G.Edge → A) → A
  | _, .nil, _ => 0
  | _, .cons p e, b => b e.1 + act S (a e.1) (phi a p b)

/-- The empty sum in Theorem 9.23 starts the recursion for transported corrections in the additive
kernel. -/
@[simp] theorem phi_nil (a : G.Edge → E) (v : G.Vertex) (b : G.Edge → A) :
    phi S a (Quiver.Path.nil (a := v)) b = 0 := rfl

/-- Appending an edge adds its correction after transporting the preceding correction. -/
@[simp] theorem phi_appendEdge (a : G.Edge → E) (e : G.Edge)
    {v : G.Vertex} (p : Path G v (G.src e)) (b : G.Edge → A) :
    phi S a (appendEdge G e p) b = b e + act S (a e) (phi S a p b) := rfl

/-- The vertex differential uses target minus transported source, the sign convention of Chapter 9. -/
def d0 (a : G.Edge → E) : (G.Vertex → A) →+ (G.Edge → A) where
  toFun k e := k (G.dst e) - act S (a e) (k (G.src e))
  map_zero' := by ext; simp
  map_add' := by intro k l; ext; simp [add_sub_add_comm]

/-- Corrections on a fixed path add as kernel cochains. -/
theorem phi_add (a : G.Edge → E) {v w} (p : Path G v w) (b c : G.Edge → A) :
    phi S a p (b+c) = phi S a p b + phi S a p c := by
  induction p with
  | nil => simp [phi]
  | cons p e ih => simp only [phi, ih, Pi.add_apply, map_add, add_add_add_comm]

/-- The zero correction accumulates to zero on every path. -/
theorem phi_zero (a : G.Edge → E) {v w} (p : Path G v w) :
    phi S a p 0 = 0 := by
  induction p with
  | nil => simp only [phi]
  | cons p e ih => simp [phi, ih]

/-- The edge differential subtracts the right word correction from the left word correction. -/
def d1 (a : G.Edge → E) : (G.Edge → A) →+ (L.Rel → A) where
  toFun b f := phi S a (L.lhs f) b - phi S a (L.rhs f) b
  map_zero' := by ext; simp [phi_zero]
  map_add' := by intro b c; ext; simp [phi_add, add_sub_add_comm]

/-- Evaluate the edge differential on an original primitive path Law. -/
theorem d1_apply (a : G.Edge → E) (b : G.Edge → A) (f : L.Rel) :
    d1 L S a b f = phi S a (L.lhs f) b - phi S a (L.rhs f) b := rfl

/-- Original group-valued path equations evaluated on the named edges. -/
def Satisfies {M : Type*} [Monoid M] (a : G.Edge → M) : Prop :=
  ∀ f, word a (L.lhs f) = word a (L.rhs f)

variable {L S}
/-- Arbitrary pointwise lifts of the visible edge assignment, before imposing path equations. -/
structure Reference (S : GroupExtension (Multiplicative A) E H) (h : G.Edge → H) where
  /-- Chosen original group element over each edge. -/
  edge : G.Edge → E
  /-- Each choice projects to the prescribed visible value. -/
  over : ∀ e, S.rightHom (edge e) = h e

/-- Actual edge lifts satisfying every primitive law in the extension group. -/
abbrev Lift (L : Laws G) (S : GroupExtension (Multiplicative A) E H) (h : G.Edge → H) :=
  {a : Reference S h // Satisfies L a.edge}

variable (L S) {h : G.Edge → H}

/-- Projecting a reference word recovers the visible word along the same path. -/
private theorem word_over (r : Reference S h) {v w} (p : Path G v w) :
    S.rightHom (word r.edge p) = word h p := by
  induction p with
  | nil => simp only [word, map_one]
  | cons p e ih => rw [word, word, map_mul, r.over, ih]

/-- The visible law forces the original word discrepancy into the embedded kernel. -/
theorem defect_in_range (hh : Satisfies L h) (r : Reference S h) (f : L.Rel) :
    word r.edge (L.lhs f) * (word r.edge (L.rhs f))⁻¹ ∈ S.inl.range := by
  apply ratio_in_range
  rw [word_over, word_over, hh f]

/-- The unique kernel coordinate of the left word times the inverse right word. -/
def delta (hh : Satisfies L h) (r : Reference S h) (f : L.Rel) : A :=
  (Classical.choose (defect_in_range L S hh r f)).toAdd

/-- The defect maps back to the discrepancy in the original extension group. -/
theorem inl_delta (hh : Satisfies L h) (r : Reference S h) (f : L.Rel) :
    S.inl (.ofAdd (delta L S hh r f)) =
      word r.edge (L.lhs f) * (word r.edge (L.rhs f))⁻¹ :=
  Classical.choose_spec (defect_in_range L S hh r f)

/-- Multiply each reference edge on the left by the indicated kernel element. -/
def correct (r : Reference S h) (b : G.Edge → A) : Reference S h where
  edge e := S.inl (.ofAdd (b e)) * r.edge e
  over e := by rw [map_mul, S.rightHom_inl, one_mul, r.over]

/-- Pointwise edge equality determines a reference over fixed visible values. -/
private theorem ref_ext {r t : Reference S h} (he : ∀ e, r.edge e = t.edge e) : r = t := by
  cases r; cases t
  congr
  exact funext he

/-- A zero correction leaves all reference edges fixed. -/
theorem correct_zero (r : Reference S h) : correct S r 0 = r := by
  apply ref_ext
  intro e
  change incl S 0 * _ = _
  rw [incl_zero, one_mul]

/-- Successive left corrections compose by addition of their coordinates. -/
theorem correct_add (r : Reference S h) (a b : G.Edge → A) :
    correct S (correct S r b) a = correct S r (a+b) := by
  apply ref_ext
  intro e
  change incl S (a e) * (incl S (b e) * _) = incl S (a e + b e) * _
  rw [incl_add, mul_assoc]

/-- Cancelling the reference edge recovers its kernel correction uniquely. -/
private theorem correct_injective (r : Reference S h) : Function.Injective (correct S r) := by
  intro a b he
  funext e
  apply incl_injective S
  exact mul_right_cancel (congrArg (fun t : Reference S h => t.edge e) he)

/-- Any other pointwise reference is obtained by a unique edge correction. -/
theorem unique_reference_correction (r t : Reference S h) :
    ∃! b : G.Edge → A, correct S r b = t := by
  have hr (e : G.Edge) := ratio_in_range S ((t.over e).trans (r.over e).symm)
  let b (e : G.Edge) := (Classical.choose (hr e)).toAdd
  have hb : correct S r b = t := by
    apply ref_ext
    intro e
    change S.inl (Classical.choose (hr e)) * r.edge e = _
    rw [Classical.choose_spec (hr e), inv_mul_cancel_right]
  exact ⟨b, hb, fun _ he => correct_injective S r (he.trans hb.symm)⟩

/-- Theorem 9.23. The accumulated correction evaluates to the change of the original group word. -/
theorem word_correct (r : Reference S h) (b : G.Edge → A) {v w} (p : Path G v w) :
    word (correct S r b).edge p = S.inl (.ofAdd (phi S r.edge p b)) * word r.edge p := by
  induction p with
  | nil => simp only [word, phi, ofAdd_zero, map_one, one_mul]
  | cons p e ih =>
    simp only [word, phi]
    change (incl S (b e.1) * r.edge e.1) * word (correct S r b).edge p =
      incl S (b e.1 + act S (r.edge e.1) (phi S r.edge p b)) * (r.edge e.1 * _)
    rw [ih, incl_add, incl_act]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- Internal vertex terms cancel along a path, leaving the two endpoint terms. -/
theorem phi_d0 (r : Reference S h) (k : G.Vertex → A) {v w} (p : Path G v w) :
    phi S r.edge p (d0 S r.edge k) = k w - act S (word r.edge p) (k v) := by
  induction p with
  | nil => simp [phi, word, act_one_apply]
  | cons p e ih =>
    simp only [phi, word]
    change k (G.dst e.1) - act S _ (k (G.src e.1)) +
      act S _ (phi S r.edge p (d0 S r.edge k)) = _ - act S (_ * _) _
    rw [e.2.1, e.2.2, ih, map_sub, act_mul_apply, sub_add_sub_cancel]

/-- Theorem 9.23. Parallel visible laws make the two differentials a complex. -/
theorem d1_d0 (hh : Satisfies L h) (r : Reference S h) :
    (d1 L S r.edge).comp (d0 S r.edge) = 0 := by
  ext k f
  change phi S r.edge (L.lhs f) _ - phi S r.edge (L.rhs f) _ = 0
  rw [phi_d0, phi_d0, act_independent S (show S.rightHom (word r.edge (L.lhs f)) =
    S.rightHom (word r.edge (L.rhs f)) by rw [word_over, word_over, hh f]), sub_self]

/-- Compute the embedded additive defect as the ratio of the two lifted words. -/
private theorem incl_delta (hh : Satisfies L h) (r : Reference S h) (f : L.Rel) :
    incl S (delta L S hh r f) = word r.edge (L.lhs f) * (word r.edge (L.rhs f))⁻¹ :=
  inl_delta L S hh r f

/-- Changing a reference translates the entire defect by its edge differential. -/
theorem delta_correct (hh : Satisfies L h) (r : Reference S h) (b : G.Edge → A) :
    delta L S hh (correct S r b) = delta L S hh r + d1 L S r.edge b := by
  funext f
  apply incl_injective S
  change incl S (delta L S hh (correct S r b) f) =
    incl S (delta L S hh r f + (phi S r.edge (L.lhs f) b - phi S r.edge (L.rhs f) b))
  rw [incl_delta, word_correct, word_correct, sub_eq_add_neg,
    add_left_comm, incl_add, incl_add, incl_neg, incl_delta, mul_inv_rev]
  simp only [mul_assoc]

/-- A reference satisfies the primitive equations exactly when every word defect vanishes. -/
private theorem delta_zero_iff (hh : Satisfies L h) (r : Reference S h) :
    delta L S hh r = 0 ↔ Satisfies L r.edge := by
  constructor
  · intro hd f
    apply mul_inv_eq_one.mp
    rw [← inl_delta L S hh r, hd]
    exact incl_zero S
  · intro hl
    funext f
    apply incl_injective S
    rw [incl_delta, hl f, mul_inv_cancel]
    exact (incl_zero S).symm

/-- Translate the path equations on corrected edges into the inhomogeneous cochain equation. -/
private theorem lawful_correct_iff (hh : Satisfies L h) (r : Reference S h) (b : G.Edge → A) :
    Satisfies L (correct S r b).edge ↔ d1 L S r.edge b = -delta L S hh r := by
  rw [← delta_zero_iff L S hh, delta_correct, add_comm, add_eq_zero_iff_eq_neg]

/-- Pathwise accumulation depends only on the visible values of the reference edges. -/
private theorem phi_reference (r t : Reference S h) {v w} (p : Path G v w) (b : G.Edge → A) :
    phi S r.edge p b = phi S t.edge p b := by
  induction p with
  | nil => simp only [phi]
  | cons p e ih =>
    simp only [phi, ih, act_independent S ((r.over e.1).trans (t.over e.1).symm)]

/-- Both sides of each primitive path differential depend only on visible edge values. -/
theorem d1_reference (r t : Reference S h) : d1 L S r.edge = d1 L S t.edge := by
  ext b f
  change phi S r.edge _ b - phi S r.edge _ b = phi S t.edge _ b - phi S t.edge _ b
  rw [phi_reference S r t, phi_reference S r t]

/-- The vertex differential depends only on the prescribed visible assignment. -/
theorem d0_reference (r t : Reference S h) : d0 S r.edge = d0 S t.edge := by
  ext k e
  change _ - act S (r.edge e) _ = _ - act S (t.edge e) _
  rw [act_independent S ((r.over e).trans (t.over e).symm)]

/-- Theorem 9.23. Solutions of the inhomogeneous correction equation parameterize the actual lifts. -/
theorem solutions (hh : Satisfies L h) (r : Reference S h) :
    ∃ T : {b // d1 L S r.edge b = -delta L S hh r} ≃ Lift L S h,
      ∀ b, (T b).1 = correct S r b.1 := by
  let F (b : {b // d1 L S r.edge b = -delta L S hh r}) : Lift L S h :=
    ⟨correct S r b.1, (lawful_correct_iff L S hh r b.1).2 b.2⟩
  have hinj : Function.Injective F := fun _ _ e =>
    Subtype.ext (correct_injective S r (congrArg Subtype.val e))
  have hsur : Function.Surjective F := by
    intro t
    obtain ⟨b, hb, _⟩ := unique_reference_correction S r t.1
    have hl : Satisfies L (correct S r b).edge := hb ▸ t.2
    exact ⟨⟨b, (lawful_correct_iff L S hh r b).1 hl⟩, Subtype.ext hb⟩
  exact ⟨Equiv.ofBijective F ⟨hinj, hsur⟩, fun _ => rfl⟩

/-- Theorem 9.23. The cokernel class vanishes precisely when a lawful lift exists. -/
theorem obstruction (hh : Satisfies L h) (r : Reference S h) :
    Nonempty (Lift L S h) ↔
      (QuotientAddGroup.mk (delta L S hh r) : (L.Rel → A) ⧸ (d1 L S r.edge).range) = 0 := by
  obtain ⟨T, _⟩ := solutions L S hh r
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨t⟩
    let b := T.symm t
    exact ⟨-b.1, by rw [map_neg, b.2, neg_neg]⟩
  · rintro ⟨b, hb⟩
    exact ⟨T ⟨-b, by rw [map_neg, hb]⟩⟩

/-- Reidentify vertex fibers by kernel elements and conjugate each edge at its endpoints. -/
def gaugeRelated (s t : Lift L S h) : Prop :=
  ∃ k : G.Vertex → A, ∀ e, t.1.edge e =
    S.inl (.ofAdd (k (G.dst e))) * s.1.edge e * (S.inl (.ofAdd (k (G.src e))))⁻¹

/-- The quotient of actual lifts by vertex reidentifications. -/
abbrev Orbit := Quot (gaugeRelated L S (h := h))

/-- Equality of orbit classes is witnessed by one simultaneous vertex reidentification. -/
theorem orbit_eq_iff (s t : Lift L S h) :
    (Quot.mk _ s : Orbit L S (h := h)) = Quot.mk _ t ↔ gaugeRelated L S s t := by
  let R : Setoid (Lift L S h) := {
    r := gaugeRelated L S
    iseqv := {
      refl := fun a => ⟨0, fun e => by
        change _ = incl S 0 * _ * (incl S 0)⁻¹
        simp [incl_zero]⟩
      symm := by
        rintro a b ⟨k, hk⟩
        refine ⟨-k, fun e => ?_⟩
        change _ = incl S (-k _) * b.1.edge e * (incl S (-k _))⁻¹
        rw [hk, incl_neg, incl_neg]
        simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      trans := by
        rintro a b c ⟨k, hk⟩ ⟨j, hj⟩
        refine ⟨j+k, fun e => ?_⟩
        change _ = incl S (j _ + k _) * _ * (incl S (j _ + k _))⁻¹
        rw [hj, hk, incl_add, incl_add, mul_inv_rev]
        simp only [mul_assoc] }}
  exact ⟨fun he => @Quotient.exact _ R _ _ he, Quot.sound⟩

/-- The vertex differential computes the original endpoint conjugations edge by edge. -/
theorem gauge_correction (r : Reference S h) (b : G.Edge → A) (k : G.Vertex → A) (e : G.Edge) :
    (correct S r (b + d0 S r.edge k)).edge e =
      S.inl (.ofAdd (k (G.dst e))) * (correct S r b).edge e * (S.inl (.ofAdd (k (G.src e))))⁻¹ := by
  change incl S (b e + (k _ - act S (r.edge e) (k _))) * r.edge e =
    incl S (k _) * (incl S (b e) * r.edge e) * (incl S (k _))⁻¹
  rw [sub_eq_add_neg, add_left_comm, incl_add, incl_add, incl_neg, incl_act]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- The vertex coboundaries viewed inside edge cocycles. -/
def boundaries (r : Reference S h) : AddSubgroup (d1 L S r.edge).ker :=
  (d0 S r.edge).range.comap (d1 L S r.edge).ker.subtype

/-- Identify simultaneous endpoint conjugation with a vertex coboundary in edge coordinates. -/
private theorem gauge_iff_correction (r : Reference S h) (s t : Lift L S h) :
    gaugeRelated L S s t ↔ ∃ k : G.Vertex → A, t.1 = correct S s.1 (d0 S r.edge k) := by
  have he (k : G.Vertex → A) (e : G.Edge) :
      (correct S s.1 (d0 S r.edge k)).edge e =
      incl S (k (G.dst e)) * s.1.edge e * (incl S (k (G.src e)))⁻¹ := by
    simpa only [d0_reference S r s.1, zero_add, correct_zero] using
      gauge_correction S s.1 0 k e
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, ref_ext S fun e => (hk e).trans (he k e).symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, fun e => (congrArg (fun a : Reference S h => a.edge e) hk).trans (he k e)⟩

/-- Apply an edge cocycle to a lawful lift chosen as the origin. -/
private def basedLift (hh : Satisfies L h) (r : Reference S h) (s : Lift L S h)
    (z : (d1 L S r.edge).ker) : Lift L S h :=
  ⟨correct S s.1 z.1, (lawful_correct_iff L S hh s.1 z.1).2 (by
    rw [(delta_zero_iff L S hh s.1).2 s.2, neg_zero, d1_reference L S s.1 r]
    exact z.2)⟩

/-- Use a lawful origin to identify edge cocycles with all lawful lifts. -/
private def liftChart (hh : Satisfies L h) (r : Reference S h) (s : Lift L S h) :
    (d1 L S r.edge).ker ≃ Lift L S h := by
  apply Equiv.ofBijective (basedLift L S hh r s)
  constructor
  · intro a b he
    exact Subtype.ext (correct_injective S s.1 (congrArg Subtype.val he))
  · intro t
    obtain ⟨b, hb, _⟩ := unique_reference_correction S s.1 t.1
    have hl : Satisfies L (correct S s.1 b).edge := hb ▸ t.2
    have hc := (lawful_correct_iff L S hh s.1 b).1 hl
    rw [(delta_zero_iff L S hh s.1).2 s.2, neg_zero, d1_reference L S s.1 r] at hc
    exact ⟨⟨b, hc⟩, Subtype.ext hb⟩

/-- In the chart based at a lawful lift, translation by a cocycle corrects the original edges. -/
private theorem chart_add (hh : Satisfies L h) (r : Reference S h) (s : Lift L S h)
    (z w : (d1 L S r.edge).ker) :
    (liftChart L S hh r s (z+w)).1 = correct S (liftChart L S hh r s w).1 z.1 :=
  (correct_add S s.1 z.1 w.1).symm

/-- Transport the regular additive torsor of a group across an equivalence to its set of points. -/
def chartTorsor {D P : Type*} [AddGroup D] (F : D ≃ P) : AddTorsor D P where
  vadd z p := F (z + F.symm p)
  vsub p q := F.symm p - F.symm q
  nonempty := ⟨F 0⟩
  zero_vadd p := by
    change F (0 + F.symm p) = p
    rw [zero_add, F.apply_symm_apply]
  add_vadd z w p := by
    change F ((z+w) + F.symm p) = F (z + F.symm (F (w + F.symm p)))
    rw [F.symm_apply_apply, add_assoc]
  vsub_vadd' p q := by
    change F ((F.symm p - F.symm q) + F.symm q) = p
    rw [sub_add_cancel, F.apply_symm_apply]
  vadd_vsub' z p := by
    change F.symm (F (z + F.symm p)) - F.symm p = z
    rw [F.symm_apply_apply, add_sub_cancel_right]

/-- Theorem 9.23. Edge cocycles act freely and transitively on nonempty lawful lifts. -/
theorem lift_torsor (hh : Satisfies L h) (r : Reference S h) (s : Lift L S h) :
    ∃ T : AddTorsor (d1 L S r.edge).ker (Lift L S h),
      ∀ z t, (T.vadd z t).1 = correct S t.1 z.1 := by
  let F := liftChart L S hh r s
  refine ⟨chartTorsor F, fun z t => ?_⟩
  obtain ⟨w, rfl⟩ := F.surjective t
  change (F (z + F.symm (F w))).1 = _
  rw [F.symm_apply_apply]
  exact chart_add L S hh r s z w

/-- Two cocycle coordinates give the same gauge orbit exactly when their difference is a coboundary. -/
private theorem chart_classes_eq (hh : Satisfies L h) (r : Reference S h) (s : Lift L S h)
    (z w : (d1 L S r.edge).ker) :
    (Quot.mk _ (liftChart L S hh r s z) : Orbit L S (h := h)) =
      Quot.mk _ (liftChart L S hh r s w) ↔
    (QuotientAddGroup.mk z : (d1 L S r.edge).ker ⧸ boundaries L S r) =
      QuotientAddGroup.mk w := by
  conv_lhs => rw [eq_comm]
  rw [orbit_eq_iff, gauge_iff_correction L S r, QuotientAddGroup.eq_iff_sub_mem]
  change (∃ k, correct S s.1 z.1 = correct S (correct S s.1 w.1) (d0 S r.edge k)) ↔
    ∃ k, d0 S r.edge k = z.1 - w.1
  constructor
  · rintro ⟨k, hk⟩
    rw [correct_add] at hk
    exact ⟨k, (eq_sub_iff_add_eq).2 (correct_injective S s.1 hk).symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [correct_add, hk, sub_add_cancel]⟩

/-- Use a lawful origin to identify first cohomology with the gauge orbits of actual lifts. -/
private def orbitChart (hh : Satisfies L h) (r : Reference S h) (s : Lift L S h) :
    ((d1 L S r.edge).ker ⧸ boundaries L S r) ≃ Orbit L S (h := h) := by
  let F := liftChart L S hh r s
  let f : (d1 L S r.edge).ker ⧸ boundaries L S r → Orbit L S (h := h) :=
    Quotient.lift (fun z => Quot.mk _ (F z)) fun z w he =>
      (chart_classes_eq L S hh r s z w).2 (Quotient.sound he)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a, b using Quotient.inductionOn₂ with
    | _ z w => exact (chart_classes_eq L S hh r s z w).1
  · intro q
    induction q using Quot.inductionOn with
    | _ t =>
      obtain ⟨z, rfl⟩ := F.surjective t
      exact ⟨QuotientAddGroup.mk z, rfl⟩

/-- A cocycle represents the orbit of the actual lift obtained by correcting the chosen origin. -/
private theorem orbitChart_mk (hh : Satisfies L h) (r : Reference S h) (s : Lift L S h)
    (z : (d1 L S r.edge).ker) :
    orbitChart L S hh r s (QuotientAddGroup.mk z) = Quot.mk _ (liftChart L S hh r s z) := rfl

/-- Theorem 9.23. The induced action on reidentification classes is a first-cohomology torsor. -/
theorem orbit_torsor (hh : Satisfies L h) (r : Reference S h) (s : Lift L S h) :
    ∃ T : AddTorsor ((d1 L S r.edge).ker ⧸ boundaries L S r) (Orbit L S (h := h)),
      ∀ (z : (d1 L S r.edge).ker) (t t' : Lift L S h), t'.1 = correct S t.1 z.1 →
        T.vadd (QuotientAddGroup.mk z) (Quot.mk _ t) = Quot.mk _ t' := by
  let F := orbitChart L S hh r s
  refine ⟨chartTorsor F, fun z t t' he => ?_⟩
  obtain ⟨w, rfl⟩ := (liftChart L S hh r s).surjective t
  have hw : F (QuotientAddGroup.mk w) = Quot.mk _ (liftChart L S hh r s w) := rfl
  change F (QuotientAddGroup.mk z + F.symm _) = _
  rw [← hw, F.symm_apply_apply]
  change F (QuotientAddGroup.mk (z+w)) = _
  rw [orbitChart_mk]
  exact congrArg (Quot.mk _) (Subtype.ext ((chart_add L S hh r s z w).trans he.symm))

/-- Theorem 9.23. Exactly the degree-zero cocycles fix the original edges. -/
theorem stabilizer (r : Reference S h) (s : Lift L S h) (k : G.Vertex → A) :
    (∀ e, S.inl (.ofAdd (k (G.dst e))) * s.1.edge e * (S.inl (.ofAdd (k (G.src e))))⁻¹ =
      s.1.edge e) ↔ k ∈ (d0 S r.edge).ker := by
  have hg (e : G.Edge) := gauge_correction S s.1 0 k e
  simp only [zero_add, correct_zero, d0_reference S s.1 r] at hg
  change _ ↔ d0 S r.edge k = 0
  constructor
  · intro he
    apply correct_injective S s.1
    rw [correct_zero]
    exact ref_ext S fun e => (hg e).trans (he e)
  · intro hk e
    rw [← hg e, hk, correct_zero]

/-- Theorem 9.23. Changing a reference translates the defect and solutions and preserves both differentials. -/
theorem rebase (hh : Satisfies L h) (r : Reference S h) (u b : G.Edge → A) :
    delta L S hh (correct S r u) = delta L S hh r + d1 L S r.edge u ∧
    correct S (correct S r u) (b-u) = correct S r b ∧
    d0 S (correct S r u).edge = d0 S r.edge ∧ d1 L S (correct S r u).edge = d1 L S r.edge := by
  exact ⟨delta_correct L S hh r u, by rw [correct_add, sub_add_cancel],
    d0_reference S _ _, d1_reference L S _ _⟩

end
end SHIGURE.AbelianKernelLifts
