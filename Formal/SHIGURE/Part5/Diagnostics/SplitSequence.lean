import Formal.SHIGURE.Part5.Diagnostics.SplitInclude
import Formal.SHIGURE.Part5.Diagnostics.SplitProject
import Formal.SHIGURE.Part5.Diagnostics.SplitLaw

/-!
# 定理16.25　Law 族全体の列と成分の列の同定

## Implementation notes

各項の成分射影を有限個並べた線形写像が全単射であり、核同型と余核の二射が同じ射影で成分の射になることをまとめる。定義16.1 のラベルは有限なので、有限直和は依存関数で表示する。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}
open HomologicalComplex Global Defect
variable {S L : Type i} {W : L → Type*} {D : ReadingData S L W}
    (P : Input D K T) (Q : Input D M U) (k : Type r) [Field k]
    (m : CellMap K M) (ρ : T → U) (hq : Q.q = ρ ∘ P.q)
    (hm : m.Compatible) (hs : m.MapsSupport ρ P.support Q.support)

variable (A B : Set U)
    (ha : Function.Bijective (lawOne P Q k m ρ hq hm hs A))
    (hb : Function.Bijective (lawOne P Q k m ρ hq hm hs B))

/-- 式(16.25a) の五項は各 Law 値の対応する項の有限直和。
定義16.1 のラベルの有限性は元の十分な読み出しから得る。 -/
theorem law_terms :
    Function.Bijective (fun x l => (ofInput P).kerUCoord (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B l x) ∧
    Function.Bijective (fun x l => (ofInput P).kerQCoord (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B l x) ∧
    Function.Bijective (fun x l => (ofInput P).cokerQCoord (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B l x) ∧
    Function.Bijective (fun x l => (ofInput P).cokerUCoord (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B l x) ∧
    Function.Bijective (fun x l => (ofInput P).lostCoord (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B l x) := by
  letI := P.finite_labels
  exact ⟨(ofInput P).kerUCoord_bijective (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B,
    (ofInput P).kerQCoord_bijective (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B,
    (ofInput P).cokerQCoord_bijective (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B,
    (ofInput P).cokerUCoord_bijective (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B,
    (ofInput P).lostCoord_bijective (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B⟩

/-- 式(16.25a) の核同型を Law 族の成分射影で同定する。各成分の局所同型は族全体から導く。 -/
theorem law_kernel_coord (l : Label D.value) :
    letI := P.finite_labels
    let X := (ofInput P)
    let Y := (ofInput Q)
    let hv := P.maps_label Q ρ hq
    ∀ z, X.kerQCoord Y k m ρ hm hs hv A B l (X.unionKernel Y k m ρ hm hs hv A B ha hb z) =
        (X.single l).unionKernel (Y.single l) k m ρ hm hs (fun j => hv j.val) A B
          ((X.comparisonOne_iff Y k m ρ hm hs hv A).mp ha l)
          ((X.comparisonOne_iff Y k m ρ hm hs hv B).mp hb l)
          (X.kerUCoord Y k m ρ hm hs hv A B l z) := by
  letI := P.finite_labels
  exact (ofInput P).coord_unionKernel (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B ha hb l

/-- 式(16.25a) の余核の包含を Law 族の成分射影で同定する。包含の式に局所同型は不要。 -/
theorem law_include_coord (l : Label D.value) :
    let X := (ofInput P)
    let Y := (ofInput Q)
    let hv := P.maps_label Q ρ hq
    ∀ z, X.cokerUCoord Y k m ρ hm hs hv A B l (X.includeQ Y k m ρ hm hs hv A B z) =
        (X.single l).includeQ (Y.single l) k m ρ hm hs (fun j => hv j.val) A B
          (X.cokerQCoord Y k m ρ hm hs hv A B l z) := by
  exact (ofInput P).coord_includeQ (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B l

/-- 式(16.25a) の余核から Z への射影を Law 族の成分射影で同定する。各成分の局所同型は族全体から導く。 -/
theorem law_project_coord (l : Label D.value) :
    letI := P.finite_labels
    let X := (ofInput P)
    let Y := (ofInput Q)
    let hv := P.maps_label Q ρ hq
    ∀ z, X.lostCoord Y k m ρ hm hs hv A B l (X.projectZ Y k m ρ hm hs hv A B ha hb z) =
        (X.single l).projectZ (Y.single l) k m ρ hm hs (fun j => hv j.val) A B
          ((X.comparisonOne_iff Y k m ρ hm hs hv A).mp ha l)
          ((X.comparisonOne_iff Y k m ρ hm hs hv B).mp hb l)
          (X.cokerUCoord Y k m ρ hm hs hv A B l z) := by
  letI := P.finite_labels
  exact (ofInput P).coord_projectZ (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B ha hb l

end SHIGURE.Diagnostic.Gluing
