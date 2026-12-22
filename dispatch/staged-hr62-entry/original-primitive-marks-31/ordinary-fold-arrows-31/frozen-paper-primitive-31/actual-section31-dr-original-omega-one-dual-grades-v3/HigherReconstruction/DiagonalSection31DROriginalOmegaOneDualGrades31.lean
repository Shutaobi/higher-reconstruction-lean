import HigherReconstruction.DiagonalSection31DROriginalOmegaOneDualSurject31

/-! Daylight between the two homogeneous polynomial wires in the actual
Ω₁ quotient. Characteristic zero is used only to separate the +1 and −1
eigenspaces of the actual parity map. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open HigherReconstruction.OddRoof.DiscChart.Weight (χ)
variable {k : Type} [Field k] [CharZero k]

theorem dualRead_parity31 (x : Forms k 1) :
    dualRead31 k (parity k 1 x) =
      TrivSqZeroExt.inl (dualRead31 k x).fst - TrivSqZeroExt.inr (dualRead31 k x).snd := by
  let z := dualRead31 k x
  have h0 : parity k 1 (poly31 k z.fst) = poly31 k z.fst := by
    simpa [χ] using (poly_hom31 z.fst).sign
  have h1 : parity k 1 (dpoly31 k z.snd) = -dpoly31 k z.snd := by
    calc
      parity k 1 (dpoly31 k z.snd) = χ k 1 • dpoly31 k z.snd := (dpoly_hom31 z.snd).sign
      _ = -(dpoly31 k z.snd) :=
        (congrArg (fun c : k => c • dpoly31 k z.snd)
          (show χ k 1 = (-1:k) by simp [χ])).trans (neg_one_smul k (dpoly31 k z.snd))
  have h : parity k 1 x = poly31 k z.fst - dpoly31 k z.snd := by
    calc
      parity k 1 x = parity k 1 (dualWrite31 k z) :=
        congrArg (parity k 1) (dualWrite_read31 x).symm
      _ = _ := by
        rw [dualWrite31, map_add, h0, h1, sub_eq_add_neg]
  rw [h, map_sub, dualRead_poly31, dualRead_dpoly31]

/-- In a field of characteristic zero, a polynomial equal to its negative is zero. -/
private theorem polynomial_eq_neg_zero31 {p : Polynomial k} (h : p = -p) : p = 0 := by
  have z : p+p = 0 := (congrArg (fun q : Polynomial k => q+p) h).trans (neg_add_cancel p)
  have t : (2:k) • p = 0 := (two_smul k p).trans z
  exact (smul_eq_zero.mp t).resolve_left (by norm_num)

theorem dualRead_even_snd_zero31 (f : piece k 1 0) : (dualRead31 k f.val).snd = 0 := by
  have s : parity k 1 f.val = f.val := by simpa [χ] using f.property.sign
  have h := dualRead_parity31 f.val
  rw [s] at h
  exact polynomial_eq_neg_zero31 (by
    simpa using congrArg TrivSqZeroExt.snd h)

theorem dualRead_odd_fst_zero31 (f : piece k 1 1) : (dualRead31 k f.val).fst = 0 := by
  have s : parity k 1 f.val = -f.val :=
    f.property.sign.trans
      ((congrArg (fun c : k => c • f.val)
        (show χ k 1 = (-1:k) by simp [χ])).trans (neg_one_smul k (f.val : Forms k 1)))
  have h := dualRead_parity31 f.val
  rw [s, map_neg] at h
  apply polynomial_eq_neg_zero31
  symm
  simpa using congrArg TrivSqZeroExt.fst h

#print axioms dualRead_parity31
#print axioms dualRead_even_snd_zero31
#print axioms dualRead_odd_fst_zero31
end HigherReconstruction.HRForms.Line
end
