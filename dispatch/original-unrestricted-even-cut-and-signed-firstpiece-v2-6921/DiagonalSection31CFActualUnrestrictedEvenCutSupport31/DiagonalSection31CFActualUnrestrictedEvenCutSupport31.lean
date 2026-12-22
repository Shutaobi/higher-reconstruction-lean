import HigherReconstruction.HHAngularTargetIso
import HigherReconstruction.DiagonalNormalWeights

/-! A single literal normalized E₀ bar component, with internal
and exterior changes fixed and with all algebraic cochains allowed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Array
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.BarTriangular
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem unrestrictedLettersCut_iff31 (d a e : ℤ) (f : Cut.Forms k I d) :
    f ∈ Cut.targetPart k I e ({a} : Set ℤ) d ↔
      Taylor.Prism.Slice P false (d-a) a e (letters P d f).val := by
  rw [Cut.targetPart_iff]
  let q := readLarge (regular (evenBar k I)) d f
  let b := (letters P d f).val
  have exterior : Shift d q e ↔ Slice P b e := change_iff P d q e
  constructor
  · intro h w
    induction w using List.ofFnRec with
    | h n v =>
      intro z hz
      have hd : d - (n:ℤ) = a := by
        by_contra hn
        have hm : d - (n:ℤ) ∉ ({a} : Set ℤ) := fun ht => hn (Set.mem_singleton_iff.mp ht)
        have hv := h.2 n hm
        have hy : (letters P d f).val (List.ofFn v) = 0 := by
          change (typed P d q).val (List.ofFn v) = _
          rw [typed_eval, show q n = 0 from hv, Submodule.coe_zero, LinearMap.zero_apply, map_zero]
        rw [hy,Finsupp.support_zero] at hz
        exact (Finset.notMem_empty z hz).elim
      have hi := change_of_grade P (letters P d f).property.2 hz
      have he := exterior.mp h.1 (List.ofFn v) z hz
      rw [List.length_ofFn] at hi
      refine ⟨?_,?_,he⟩
      · rw [List.length_ofFn]
        omega
      · omega
  · intro h
    refine ⟨exterior.mpr (fun w z hz => (h w z hz).2.2),?_⟩
    intro n hn
    change q n = 0
    apply Subtype.ext
    apply eval_ext P
    intro v
    apply P.basic.repr.injective
    change P.basic.repr ((q n).val (letterTensor (P.basic ∘ v))) = P.basic.repr 0
    rw [← typed_eval P d q v,map_zero]
    apply Finsupp.ext
    intro z
    rw [Finsupp.zero_apply]
    by_contra hz
    have hh := (h (List.ofFn v) z (Finsupp.mem_support_iff.mpr hz)).1
    rw [List.length_ofFn] at hh
    exact hn (Set.mem_singleton_iff.mpr (by omega))

#print axioms unrestrictedLettersCut_iff31
end HigherReconstruction.ContactFormal.HKR.CF.Array
