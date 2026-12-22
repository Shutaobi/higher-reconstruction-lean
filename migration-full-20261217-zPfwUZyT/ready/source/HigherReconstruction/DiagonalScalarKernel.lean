import HigherReconstruction.DiagonalScalarCreation
import HigherReconstruction.DiagonalScalarAug

/-!
# The kernel of exterior-degree-zero diagonal restriction

A product of all creation operators kills all positive exterior degree.
Modulo the regular sequence this makes the vacuum test sufficient for
the CAR kernel criterion, in any order of the full word.
-/
namespace HigherReconstruction.DiagonalScalar
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization CompletedDiagonalRegularity
open DiagonalWeights DiagonalRegularCAR DiagonalCurved DiagonalRect DiagonalExterior
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi DiagonalMixed DiagonalEnd
variable [CharZero k] (F : MvPowerSeries I (Periodic k))
    (U : Probe (Coeff k I) (period * put (difference F)))
open KoszulExteriorCone
variable [DecidableEq I]

section General
variable {R J : Type*} [CommRing R] [DecidableEq J] [Fintype J]

theorem full_left (s : List J) (hs : ∀ j, j ∈ s) (v : J → R) :
    ExteriorAlgebra.ι R v * word R s = 0 := by
  rw [← (Pi.basisFun R J).sum_repr v,map_sum,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,smul_mul_assoc,Pi.basisFun_apply,word_kills _ _ (hs i),smul_zero]

theorem full_apply (s : List J) (hs : ∀ j, j ∈ s) (x : Ext R (J → R)) :
    word R s * x = aug x • word R s := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes,← Algebra.commutes,Algebra.smul_def]
    rfl
  | add x y hx hy => rw [mul_add,hx,hy,map_add,add_smul]
  | ι_mul x v _ =>
    change word R s * (ExteriorAlgebra.ι R v * x) = aug (ExteriorAlgebra.ι R v * x) • word R s
    rw [← mul_assoc,word_swap,full_left s hs,map_mul,aug_ι,zero_mul,zero_smul]
    unfold twist
    split <;> simp

end General

abbrev W (n : ℤ) (s : List (Option I)) := (system F U).W Finset.univ n s

theorem vanish (n : ℤ) (s : List (Option I)) (z : (hom U.obj (diagonal F)).X n)
    (hz : z ∈ W F U n s) (x : U.space) : read k I (z.val x) = 0 := by
  induction s generalizing z with
  | nil =>
    rw [← selected F]
    exact test_annihilates (diagonalFrame F) n z hz _ x
  | cons i s ih =>
    obtain ⟨y,hy⟩ := ((system F U).cons_iff _ _ _ _ _).mp hz
    have he := ih _ hy
    change read k I (z.val x - inc k i (y.val x)) = 0 at he
    rwa [map_sub,read_apply (inc k i _),inc,wedge_apply,map_mul,aug_ι,zero_mul,map_zero,sub_zero] at he

theorem peel_word (s : List (Option I)) (hs : s.Nodup) :
    ∀ n (z : (hom U.obj (diagonal F)).X n),
      (∀ j x, test (diagonalFrame F) j (word (S k I) s.reverse * z.val x) = 0) →
      z ∈ W F U n s := by
  induction s with
  | nil =>
    intro n z hz
    apply (test_kernel U.frame (diagonalFrame F) n z).mpr
    intro j x
    simpa only [List.reverse_nil,word,one_mul] using hz j x
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    intro n
    rw [show n=n-1+1 by omega]
    intro z hz
    apply (system F U).strip _ (n-1) _ _ hi
    apply ih hs
    intro j x
    have he := hz j x
    have app (t : List (Option I)) :
        word (S k I) (t ++ [i]) = word (S k I) t * ExteriorAlgebra.ι (S k I) (e (Coeff k I) i) := by
      induction t with
      | nil => simp [word,e]
      | cons a t ih => rw [List.cons_append,word,ih,word,mul_assoc]
    rw [system_apply,inc,wedge_apply]
    rwa [List.reverse_cons,app,mul_assoc] at he

theorem kernel_iff (n : ℤ) (z : (hom U.obj (diagonal F)).X n) :
    z ∈ (system F U).kernel (allAxes I) n ↔ ∀ x, read k I (z.val x) = 0 := by
  rw [Data.kernel,axes_full]
  constructor
  · exact vanish F U n (allAxes I) z
  · intro hz
    apply peel_word F U (allAxes I) axes_nodup n z
    intro j x
    have h := hz x
    rw [read_apply] at h
    rw [full_apply _ (fun i => List.mem_reverse.mpr (axes_mem i)),map_smul,smul_S,h,zero_mul]

#print axioms full_apply
#print axioms peel_word
#print axioms kernel_iff
end
end HigherReconstruction.DiagonalScalar
