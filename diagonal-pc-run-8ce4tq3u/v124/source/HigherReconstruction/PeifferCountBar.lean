import HigherReconstruction.PeifferCountRows
/-! # Literal all-arity suspended equations, restriction and extension -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] {A : Type w}
set_option maxHeartbeats 500000
set_option maxRecDepth 2800

variable (ι : k →+* K)
abbrev Ops (k A : Type*) [Field k] := List A → Letters k A
def ops (m : Ops k A) : Ops K A := fun w => rowChange ι A (m w)
variable (g : A → ℤ) (m : Ops k A)

theorem site (p : ThreePieces A) :
    wordChange ι A (insertAt g m p) = insertAt g (ops ι m) p := by
  rw [insertAt,insertAt,word_smul,sign_change,map_mul,map_mul,word_base,word_base,word_letter]
  rfl

theorem insert_word (w : List A) :
    wordChange ι A (insertionBar g m (word w)) =
      insertionBar g (ops ι m) (word w) := by
  simp only [insertionBar_word,map_list_sum,List.map_map,Function.comp_def,site]

theorem insert_all (x : Words k A) :
    wordChange ι A (insertionBar g m x) =
      insertionBar g (ops ι m) (wordChange ι A x) := by
  rw [wordChange_row ι x]
  exact comb_change ι (wordChange ι A).toAddMonoidHom (word_smul ι) _ _
    (fun i => insert_word ι g m (FreeMonoid.toList i)) x

theorem double (w : List A) :
    wordChange ι A (insertionBar g m (insertionBar g m (word w))) =
      insertionBar g (ops ι m) (insertionBar g (ops ι m) (word w)) := by
  rw [insert_all,insert_word]

structure Minimal (g : A → ℤ) (m : Ops k A) : Prop where
  empty : m [] = 0
  unary : ∀ i, m [i] = 0
  grade : ∀ w i, i ∈ (m w).support → g i = degree g w + 1
  square : ∀ w, insertionBar g m (insertionBar g m (word w)) = 0

theorem Minimal.full (h : Minimal g m) :
    (insertionBar g m).comp (insertionBar g m) = 0 := by
  apply Finsupp.lhom_ext
  intro i r
  have e : (Finsupp.single i r : Words k A) = r • word (FreeMonoid.toList i) := by
    change MonoidAlgebra.single i r = r • MonoidAlgebra.single i (1:k)
    rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  change ((insertionBar g m).comp (insertionBar g m)) (Finsupp.single i r) = 0
  rw [e,map_smul,LinearMap.comp_apply,h.square,smul_zero]

theorem minimal_iff : Minimal g (ops ι m) ↔ Minimal g m := by
  have hz (w : List A) : ops ι m w = 0 ↔ m w = 0 := by
    unfold ops
    exact ⟨fun h => row_inj ι (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩
  constructor
  · intro h
    refine ⟨(hz _).mp h.empty,fun i => (hz _).mp (h.unary i),fun w i hi => ?_,fun w => ?_⟩
    · exact h.grade w i (by rw [ops,row_support];exact hi)
    · exact word_inj ι (by rw [double,h.square,map_zero])
  · intro h
    refine ⟨(hz _).mpr h.empty,fun i => (hz _).mpr (h.unary i),fun w i hi => ?_,fun w => ?_⟩
    · rw [ops,row_support] at hi
      exact h.grade w i hi
    · rw [← double,h.square,map_zero]

theorem Cover.operations [Countable A] : Cover (fun L : Subfield k =>
    ∃ m₀, ops L.subtype m₀ = m) := by
  refine Cover.imp (Cover.all (P := fun w (L : Subfield k) =>
    ∃ y, rowChange L.subtype A y = m w) (fun _ => Cover.rows _)) ?_
  intro L h
  choose m₀ h₀ using h
  exact ⟨m₀,funext h₀⟩

#print axioms Minimal.full
#print axioms minimal_iff
#print axioms Cover.operations

end HigherReconstruction.ContactDescent.Small

