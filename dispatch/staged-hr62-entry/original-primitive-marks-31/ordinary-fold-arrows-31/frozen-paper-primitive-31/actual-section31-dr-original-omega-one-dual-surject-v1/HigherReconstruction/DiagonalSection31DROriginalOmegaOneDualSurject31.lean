import HigherReconstruction.DiagonalSection31DROriginalOmegaOneDualWrite31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneDualReadback31

/-! Every form on the actual one-simplex is the writeback of its two
polynomial coordinates. The generation proof uses the original four
barycentric generators, not a replacement for the form algebra. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
theorem time_last31 : x k (1 : Fin 2) false = 1 - time31 k := by
  have h := sumT k 1
  rw [Fin.sum_univ_two] at h
  change time31 k + x k (1 : Fin 2) false = 1 at h
  rw [← h]
  abel

omit [CharZero k] in
theorem dtime_last31 : x k (1 : Fin 2) true = -dtime31 k := by
  have h := sumD k 1
  rw [Fin.sum_univ_two] at h
  change dtime31 k + x k (1 : Fin 2) true = 0 at h
  calc
    x k (1 : Fin 2) true = (dtime31 k + x k (1 : Fin 2) true) - dtime31 k := by abel
    _ = -dtime31 k := by rw [h, zero_sub]

omit [CharZero k] in
theorem dualWrite_inl31 (p : Polynomial k) :
    dualWrite31 k (TrivSqZeroExt.inl p) = poly31 k p := by
  simp only [dualWrite31, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, map_zero, add_zero]

omit [CharZero k] in
theorem dualWrite_inr31 (p : Polynomial k) :
    dualWrite31 k (TrivSqZeroExt.inr p) = dpoly31 k p := by
  simp only [dualWrite31, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_zero, zero_add]

theorem dualWrite_read31 (a : Forms k 1) : dualWrite31 k (dualRead31 k a) = a := by
  refine generate (P:=fun a : Forms k 1 => dualWrite31 k (dualRead31 k a) = a)
    ?_ ?_ ?_ ?_ a
  · intro c
    have e : algebraMap k (Forms k 1) c = poly31 k (Polynomial.C c) := by
      simp only [poly31, Polynomial.aeval_C]
    rw [e, dualRead_poly31, dualWrite_inl31]
  · intro i b
    fin_cases i
    · cases b
      · change dualWrite31 k (dualRead31 k (time31 k)) = time31 k
        rw [dualRead_time31, dualWrite_inl31]
        exact Polynomial.aeval_X _
      · change dualWrite31 k (dualRead31 k (dtime31 k)) = dtime31 k
        rw [dualRead_dtime31, dualWrite_inr31]
        change poly31 k 1 * dtime31 k = dtime31 k
        rw [map_one, one_mul]
    · cases b
      · change dualWrite31 k (dualRead31 k (x k (1 : Fin 2) false)) = x k (1 : Fin 2) false
        rw [dualRead31, descend_x]
        change dualWrite31 k (TrivSqZeroExt.inl (1 - Polynomial.X)) = x k (1 : Fin 2) false
        rw [dualWrite_inl31, time_last31, map_sub, map_one]
        exact congrArg (fun a : Forms k 1 => 1 - a) (Polynomial.aeval_X _)
      · change dualWrite31 k (dualRead31 k (x k (1 : Fin 2) true)) = x k (1 : Fin 2) true
        rw [dualRead31, descend_x]
        change dualWrite31 k (TrivSqZeroExt.inr (-1)) = x k (1 : Fin 2) true
        rw [dualWrite_inr31, dtime_last31, map_neg]
        change -(poly31 k 1 * dtime31 k) = -dtime31 k
        rw [map_one, one_mul]
  · intro b c hb hc
    rw [map_mul, dualWrite_mul31, hb, hc]
  · intro b c hb hc
    rw [map_add, dualWrite_add31, hb, hc]

#print axioms time_last31
#print axioms dtime_last31
#print axioms dualWrite_read31
end HigherReconstruction.HRForms.Line
end
