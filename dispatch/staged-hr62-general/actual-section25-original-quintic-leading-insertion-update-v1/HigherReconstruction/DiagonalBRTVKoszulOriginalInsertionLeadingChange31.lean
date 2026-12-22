import HigherReconstruction.HHBarLiftPrimitive
import HigherReconstruction.BarNormalizedDefect

/-! A change of the original insertion coefficients which is zero on
strictly shorter words has a single letter as its first change. This
uses the actual relative coderivation and its actual corestriction;
neither insertion is required to square to zero. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHBarMap.DGSide.Lift
universe u
variable {k A : Type u} [Field k] (g : A → ℤ)

theorem originalPlusInsertion_diff_word31 (m' m : List A → Letters k A) (w : List A) :
    insertionBar g m' (word w) - insertionBar g m (word w) =
      insertionBar g (m'-m) (word w) := by
  simp only [insertionBar_word]
  generalize insertionSites w = l
  induction l with
  | nil => simp
  | cons p l ih =>
    have site : insertAt g (m'-m) p = insertAt g m' p - insertAt g m p := by
      simp only [insertAt,Pi.sub_apply,map_sub,mul_sub,sub_mul,smul_sub]
    simp only [List.map_cons,List.sum_cons,site,← ih]
    abel

theorem originalPlusInsertion_strictBefore31 (m : List A → Letters k A) (n : ℕ)
    (short : ∀ v : List A, v.length < n → m v = 0) : Fil n (insertionBar g m) := by
  intro v hv
  rw [insertionBar_word]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨⟨l,t,r⟩,mem,rfl⟩ := List.mem_map.mp hy
  have len := congrArg List.length (mem_insertionSites.mp mem).1
  simp only [List.length_append] at len
  simp [insertAt,short t (by omega)]

theorem originalPlusInsertion_firstLengthChange31 (m' m : List A → Letters k A)
    {w : List A} (ne : w ≠ [])
    (before : ∀ v : List A, v.length < w.length → m' v = m v) :
    insertionBar g m' (word w) - insertionBar g m (word w) =
      BarTriangular.letter (m' w - m w) := by
  let δ := m'-m
  have short (v : List A) (hv : v.length < w.length) : δ v = 0 := by
    change m' v - m v = 0
    rw [before v hv,sub_self]
  have rel : Relative (LinearMap.id : Words k A →ₗ[k] Words k A) (parity g)
      (insertionBar g δ) := insertion_odd g δ
  have oneLetter := relative_letter rel rfl (parity_one g) ne
    (originalPlusInsertion_strictBefore31 g δ w.length short)
  have proj : corestrict (insertionBar g δ (word w)) = δ w := by
    have h : corestrict (insertionBar g δ (word w)) = taylor δ (word w) :=
      LinearMap.congr_fun (corestrict_insertion g δ) (word w)
    refine h.trans ?_
    cases w with
    | nil => contradiction
    | cons a v => exact taylor_word δ (a :: v)
  calc
    _ = insertionBar g δ (word w) := originalPlusInsertion_diff_word31 g m' m w
    _ = BarTriangular.letter (corestrict (insertionBar g δ (word w))) := oneLetter
    _ = _ := congrArg (fun l : Letters k A => BarTriangular.letter l) proj

#print axioms originalPlusInsertion_diff_word31
#print axioms originalPlusInsertion_strictBefore31
#print axioms originalPlusInsertion_firstLengthChange31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
