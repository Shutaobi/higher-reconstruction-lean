import HigherReconstruction.HRMarkedCFAffinePoint31
import HigherReconstruction.DiagonalAngularFaceStarDomain

/-! The literal Conf⁺_{b+1,m} of CF A.8 is the positive affine group
parameters times the original Lean OpenChart with first aerial point i.
The ordered real points and distinct aerial points are preserved, not
changed by a different chart selection. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {b m : ℕ}
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 145000

@[ext] structure CFConfPlus31 (K : Type z) [Field K] [LinearOrder K] (b m : ℕ) where
  air : Fin (b+1) → K × K
  real : Fin m → K
  positive : ∀ i, 0 < (air i).2
  distinct : Function.Injective air
  ordered : StrictMono real

abbrev CFPositiveAffine31 (K : Type z) [Field K] [LinearOrder K] :=
  {a : K × K // 0 < a.2}

def cfNormalizeAffineRaw31 (U : CFConfPlus31 K b m) : Chart K b m
  | .inl (i,false) => ((U.air i.succ).1 - (U.air 0).1) / (U.air 0).2
  | .inl (i,true) => (U.air i.succ).2 / (U.air 0).2
  | .inr j => (U.real j - (U.air 0).1) / (U.air 0).2

set_option linter.unusedSectionVars false in
theorem cfNormalizeAffineAerial31 (U : CFConfPlus31 K b m) (i : Fin (b+1)) :
    aerial (cfNormalizeAffineRaw31 U) i =
      cfAffinePointNormalize31 (U.air 0).1 (U.air 0).2 (U.air i) := by
  cases i using Fin.cases with
  | zero =>
    change (0,1) = (((U.air 0).1-(U.air 0).1)/(U.air 0).2,(U.air 0).2/(U.air 0).2)
    rw [sub_self,zero_div,div_self (ne_of_gt (U.positive 0))]
  | succ i => rfl

def cfNormalizeAffine31 (U : CFConfPlus31 K b m) : OpenChart K b m := by
  refine ⟨cfNormalizeAffineRaw31 U,?_,?_,?_⟩
  · intro i
    rw [cfNormalizeAffineAerial31]
    exact div_pos (U.positive i) (U.positive 0)
  · intro i j h
    rw [cfNormalizeAffineAerial31,cfNormalizeAffineAerial31] at h
    exact U.distinct (cfAffineNormalize_injective31 _ _ (ne_of_gt (U.positive 0)) h)
  · intro i j h
    change (U.real i - (U.air 0).1) / (U.air 0).2 <
      (U.real j - (U.air 0).1) / (U.air 0).2
    exact div_lt_div_of_pos_right (sub_lt_sub_right (U.ordered h) _) (U.positive 0)

def cfRestoreAffine31 (p : CFPositiveAffine31 K) (x : OpenChart K b m) : CFConfPlus31 K b m where
  air := fun i => cfAffinePoint31 p.val.1 p.val.2 (aerial x.val i)
  real := fun j => p.val.1 + p.val.2*(x.val (.inr j))
  positive := fun i => mul_pos p.property (x.property.1 i)
  distinct := fun _ _ h => x.property.2.1
    (cfAffinePoint_injective31 p.val.1 p.val.2 (ne_of_gt p.property) h)
  ordered := fun _ _ h =>
    add_lt_add_left (mul_lt_mul_of_pos_left (x.property.2.2 h) p.property) p.val.1

def cfOriginalConfigAffineEquiv31 :
    CFConfPlus31 K b m ≃ CFPositiveAffine31 K × OpenChart K b m where
  toFun U := (⟨U.air 0, U.positive 0⟩,cfNormalizeAffine31 U)
  invFun p := cfRestoreAffine31 p.1 p.2
  left_inv U := by
    apply CFConfPlus31.ext
    · funext i
      change cfAffinePoint31 (U.air 0).1 (U.air 0).2 (aerial (cfNormalizeAffineRaw31 U) i) = U.air i
      rw [cfNormalizeAffineAerial31,cfAffine_restore_normalized31 _ _ (ne_of_gt (U.positive 0))]
    · funext j
      exact congrArg Prod.fst
        (cfAffine_restore_normalized31 (U.air 0).1 (U.air 0).2 (ne_of_gt (U.positive 0)) (U.real j,0))
  right_inv v := by
    rcases v with ⟨p,x⟩
    have ha : (cfRestoreAffine31 p x).air 0 = p.val := by
      change cfAffinePoint31 p.val.1 p.val.2 ((0,1) : K × K) = p.val
      apply Prod.ext
      · change p.val.1 + p.val.2*0 = p.val.1
        rw [mul_zero,add_zero]
      · change p.val.2*1 = p.val.2
        rw [mul_one]
    apply Prod.ext
    · exact Subtype.ext ha
    · apply Subtype.ext
      funext j
      rcases j with ⟨i,v⟩ | i
      · have h := cfAffine_normalize_restored31 p.val.1 p.val.2 (ne_of_gt p.property) (aerial x.val i.succ)
        cases v
        · change (((cfRestoreAffine31 p x).air i.succ).1 - ((cfRestoreAffine31 p x).air 0).1) /
            ((cfRestoreAffine31 p x).air 0).2 = x.val (.inl (i,false))
          rw [ha]
          exact congrArg Prod.fst h
        · change ((cfRestoreAffine31 p x).air i.succ).2 / ((cfRestoreAffine31 p x).air 0).2 =
            x.val (.inl (i,true))
          rw [ha]
          exact congrArg Prod.snd h
      · change ((cfRestoreAffine31 p x).real i - ((cfRestoreAffine31 p x).air 0).1) /
          ((cfRestoreAffine31 p x).air 0).2 = x.val (.inr i)
        rw [ha]
        exact congrArg Prod.fst
          (cfAffine_normalize_restored31 p.val.1 p.val.2 (ne_of_gt p.property) (x.val (.inr i),0))

#print axioms cfNormalizeAffineAerial31
#print axioms cfOriginalConfigAffineEquiv31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
