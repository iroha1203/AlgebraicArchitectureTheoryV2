import Formal.SHIGURE.Part5.Diagnostics.OrderedPair
import Formal.SHIGURE.Part5.Transport.ExactLawValues
import Formal.SHIGURE.Part5.Transport.RenameFacts

/-!
# 構成16.2a　完全な名前替えでの宣言支持

## Implementation notes

第14章の完全対応から得られる宣言の全単射に沿って参照宣言と被覆を同時に移す。添字には元の順序を保つ。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {K : I → Type u} {A B : Vocabulary I}
  {X Y : Total K (native I)}

/-- 構成16.2a に使う構成14.4 の同型の語彙成分。 -/
def voc (e : X ≅ Y) : X.obj.lang ≅ Y.obj.lang :=
  (Native.vocabulary I).mapIso ((Total.underlying K (native I)).mapIso e)

/-- 構成16.2a の宣言被覆を語彙の同型に沿って移す。 -/
def moveCover (n : A ≅ B) {U : DeclarationContext A.P} (C : DeclarationCover U) :
    DeclarationCover (Exact.context n.inv U) where
  Index := C.Index
  piece i := Exact.context n.inv (C.piece i)
  subset i := fun _ h => C.subset i h
  covers := fun h => C.covers h

/-- 構成16.2a の宣言支持が閉文脈に含まれる条件は、完全対応で保存・反映される。 -/
theorem move_closure (n : A ≅ B) (V : DeclarationContext A.P)
    (T : Set (Declaration A.P)) :
    closure (Exact.declarations n '' T) ≤ Exact.context n.inv V ↔
      closure T ≤ V := by
  rw [closure_le_iff, closure_le_iff]
  have mem (d : Declaration A.P) :
      Exact.declarations n d ∈ (Exact.context n.inv V).declarations ↔ d ∈ V.declarations := by
    change (Exact.declarations n).symm (Exact.declarations n d) ∈ V.declarations ↔ _
    rw [Equiv.symm_apply_apply]
  constructor
  · intro h d hd
    exact (mem d).mp (h ⟨d, hd, rfl⟩)
  · rintro h _ ⟨d, hd, rfl⟩
    exact (mem d).mpr (h hd)

/-- 構成16.2a で Source を同時に運んだときの所属列の一致。参照の式は原始宣言の像を指定する。 -/
theorem move_bits {S T : Type w} (b : S ≃ T) (n : A ≅ B)
    {U : DeclarationContext A.P} (C : DeclarationCover U)
    (refs : S → Set (Declaration A.P)) (refs' : T → Set (Declaration B.P))
    (hr : ∀ s, refs' (b s) = Exact.declarations n '' refs s) :
    (fun s => bits (moveCover n C) refs' (b s)) = bits C refs := by
  funext s i
  apply propext
  rw [bits_iff, bits_iff, hr]
  exact move_closure n (C.piece i) _

end SHIGURE.Diagnostic.Refinement
