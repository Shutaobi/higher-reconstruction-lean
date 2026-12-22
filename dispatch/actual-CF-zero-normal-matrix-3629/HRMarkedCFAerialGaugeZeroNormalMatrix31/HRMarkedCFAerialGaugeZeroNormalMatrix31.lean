import HigherReconstruction.HRMarkedCFAerialGaugeReorderedBlock31

/-! Actual moving outer aerial reanchor extended by the *same*
normal quotient s/v. Its zero-normal matrix is evaluated on the
real normal basis and on each original chart slot, not specified
in advance as a positive block. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {b m : ℕ}
set_option maxHeartbeats 1450000

abbrev CFAerialGaugeNormalSlots31 (b m : ℕ) := Fin 1 ⊕ Slot b m

def cfCFAerialSwapGaugeNormalJet31 (i : Fin b) (x : OpenChart K b m)
    (s ds : K) (w : Chart K b m) : K × Chart K b m :=
  let v := x.val (.inl (i,true))
  ((ds-w (.inl (i,true))*(s/v))/v,cfCFAerialSwapGaugeDirection31 i x w)

def cfCFAerialSwapGaugeZeroNormalMatrix31 (i : Fin b) (x : OpenChart K b m) :
    Matrix (CFAerialGaugeNormalSlots31 b m) (CFAerialGaugeNormalSlots31 b m) K :=
  Matrix.of fun r c =>
    let ds := Sum.elim (fun _ : Fin 1 => (1:K)) (fun _ : Slot b m => 0) c
    let w : Chart K b m :=
      Sum.elim (fun _ : Fin 1 => (0:Chart K b m)) (fun j : Slot b m => Pi.single j (1:K)) c
    let out := cfCFAerialSwapGaugeNormalJet31 i x 0 ds w
    Sum.elim (fun _ => out.1) out.2 r

theorem cfCFAerialSwapGaugeZeroNormalJet_read31 (i : Fin b) (x : OpenChart K b m)
    (ds : K) (w : Chart K b m) :
    (cfCFAerialSwapGaugeNormalJet31 i x 0 ds w).1 = ds/x.val (.inl (i,true)) := by
  simp only [cfCFAerialSwapGaugeNormalJet31,zero_div,mul_zero,sub_zero]

variable [IsStrictOrderedRing K]
theorem cfCFAerialSwapGaugeZeroNormalMatrix_block31 (i : Fin b) (x : OpenChart K b m) :
    cfCFAerialSwapGaugeZeroNormalMatrix31 i x =
      Matrix.fromBlocks (Matrix.diagonal fun _ : Fin 1 => 1/x.val (.inl (i,true))) 0 0
        (cfCFAerialSwapGaugeMatrix31 i x) := by
  apply Matrix.ext
  intro r c
  rcases r with r|r <;> rcases c with c|c
  · change (cfCFAerialSwapGaugeNormalJet31 i x 0 (1:K) (0:Chart K b m)).1 =
      (Matrix.diagonal fun _ : Fin 1 => 1/x.val (.inl (i,true))) r c
    have e : r=c := Subsingleton.elim _ _
    subst c
    rw [cfCFAerialSwapGaugeZeroNormalJet_read31,Matrix.diagonal_apply_eq]
  · change (cfCFAerialSwapGaugeNormalJet31 i x 0 0 (Pi.single c (1:K) : Chart K b m)).1 = 0
    rw [cfCFAerialSwapGaugeZeroNormalJet_read31,zero_div]
  · change cfCFAerialSwapGaugeDirection31 i x (0:Chart K b m) r = 0
    have e := congrFun (cfCFAerialSwapGaugeDirection_offPivot31 i x (0:Chart K b m) rfl rfl) r
    exact e.trans (zero_div _)
  · rfl

#print axioms cfCFAerialSwapGaugeZeroNormalJet_read31
#print axioms cfCFAerialSwapGaugeZeroNormalMatrix_block31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
