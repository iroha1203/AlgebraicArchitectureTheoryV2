import Formal.SHIGURE.Part5.Arithmetic.PrimitiveFixed

/-!
# 定理16.29　許可範囲の零次と辺輸送の可換性

## Implementation notes

禁止辺における零次の制限は、頂点の値でなく辺での差について課す。辺輸送との可換性を使うとこの差を送る写像が既に一次の比較であることが分かる。
-/

open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n'
noncomputable section
namespace SHIGURE.Ariadne.Integral
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  (φ : ∀ x, R.A x →+ R'.A x)

variable (h : ∀ e : Edge V, ∀ a : R.A e.1,
  φ e.2.1 (R.edgeRho e a) = R'.edgeRho e (φ e.1 a))

include h in
/-- 定理16.29 の零次の可換性。辺条件 h により終点から始点の輸送を引く順序を保つ。 -/
theorem send_d0 (b : R.C0) :
    atEnds φ (fun e : Edge V => e.2.1) (R.d0 b) = R'.d0 (atEnds φ id b) := by
  funext e
  rw [atEnds_apply, R.d0_edge, R'.d0_edge, map_sub, h]
  rfl

include h in
/-- 定理16.29 の一次の可換性。辺条件 h から両経路和をそれぞれ送る。 -/
theorem send_d1 (K : Cells V) (c : R.C1) :
    atEnds φ K.tgt (R.d1 K c) = R'.d1 K (atEnds φ (fun e : Edge V => e.2.1) c) := by
  funext f
  rw [atEnds_apply, R.d1_face, R'.d1_face, map_sub, send_pathSum φ h, send_pathSum φ h]

variable (L : Layout K) (S : Set L.Candidate)

/-- 定理16.29 の許可された零次の比較。固定頂点と禁止辺への微分の零を保存する。 -/
def sendZero : L.C0 R S →+ L.C0 R' S :=
  ((atEnds φ id).comp (L.C0 R S).subtype).codRestrict _ fun b => by
    refine ⟨atEnds_mem_ker_cut φ id L.P.vertices b.property.1, ?_⟩
    change R'.d0 (atEnds φ id b.val) ∈ L.C1 R' S
    rw [← send_d0 φ h]
    exact (sendOne φ L S ⟨R.d0 b.val, b.property.2⟩).property

/-- 定理16.29 の零次の比較は各頂点で指定の写像に一致する。 -/
theorem sendZero_val (b : L.C0 R S) :
    (sendZero φ h L S b).val = atEnds φ id b.val := rfl

end SHIGURE.Ariadne.Integral
