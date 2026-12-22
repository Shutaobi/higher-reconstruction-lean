import HigherReconstruction.HRMarkedCFAffineDomain31

/-! The actual positive-affine action on the given original CF raw
configuration, including real order. Its orbits are exactly fibers
of the first-aerial normalization of that same configuration. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {b m : ℕ}
set_option maxHeartbeats 1250000

def cfConfPositiveAffineAct31 (p : CFPositiveAffine31 K) (U : CFConfPlus31 K b m) :
    CFConfPlus31 K b m where
  air := fun i => cfAffinePoint31 p.val.1 p.val.2 (U.air i)
  real := fun j => p.val.1 + p.val.2 * U.real j
  positive := fun i => mul_pos p.property (U.positive i)
  distinct := fun _ _ h => U.distinct (cfAffinePoint_injective31 p.val.1 p.val.2 (ne_of_gt p.property) h)
  ordered := fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left (U.ordered h) p.property) p.val.1

def cfConfPositiveAffineMul31 (p q : CFPositiveAffine31 K) : CFPositiveAffine31 K :=
  ⟨(p.val.1 + p.val.2*q.val.1,p.val.2*q.val.2),mul_pos p.property q.property⟩

def cfConfPositiveAffineBetween31 (p q : CFPositiveAffine31 K) : CFPositiveAffine31 K :=
  ⟨(q.val.1 - (q.val.2/p.val.2)*p.val.1,q.val.2/p.val.2),div_pos q.property p.property⟩

theorem cfConfPositiveAffineBetween_mul31 (p q : CFPositiveAffine31 K) :
    cfConfPositiveAffineMul31 (cfConfPositiveAffineBetween31 p q) p = q := by
  apply Subtype.ext
  apply Prod.ext
  · change q.val.1 - (q.val.2/p.val.2)*p.val.1 + (q.val.2/p.val.2)*p.val.1 = q.val.1
    ring
  · change (q.val.2/p.val.2)*p.val.2 = q.val.2
    exact div_mul_cancel₀ _ (ne_of_gt p.property)

theorem cfConfPositiveAffineAct_restore31 (p q : CFPositiveAffine31 K) (x : OpenChart K b m) :
    cfConfPositiveAffineAct31 p (cfRestoreAffine31 q x) =
      cfRestoreAffine31 (cfConfPositiveAffineMul31 p q) x := by
  apply CFConfPlus31.ext
  · funext i
    let a := aerial x.val i
    apply Prod.ext
    · change p.val.1 + p.val.2*(q.val.1 + q.val.2*a.1) =
        (p.val.1 + p.val.2*q.val.1)+(p.val.2*q.val.2)*a.1
      ring
    · change p.val.2*(q.val.2*a.2) = (p.val.2*q.val.2)*a.2
      ring
  · funext j
    change p.val.1 + p.val.2*(q.val.1 + q.val.2*x.val (.inr j)) =
      (p.val.1 + p.val.2*q.val.1)+(p.val.2*q.val.2)*x.val (.inr j)
    ring

theorem cfConfPositiveAffineNormalize_restore31 (p : CFPositiveAffine31 K) (x : OpenChart K b m) :
    cfNormalizeAffine31 (cfRestoreAffine31 p x) = x :=
  congrArg Prod.snd ((cfOriginalConfigAffineEquiv31 (K:=K) (b:=b) (m:=m)).apply_symm_apply (p,x))

theorem cfConfPositiveAffineNormalize_act31 (p : CFPositiveAffine31 K) (U : CFConfPlus31 K b m) :
    cfNormalizeAffine31 (cfConfPositiveAffineAct31 p U) = cfNormalizeAffine31 U := by
  obtain ⟨⟨q,x⟩,rfl⟩ := (cfOriginalConfigAffineEquiv31 (K:=K) (b:=b) (m:=m)).symm.surjective U
  change cfNormalizeAffine31 (cfConfPositiveAffineAct31 p (cfRestoreAffine31 q x)) =
    cfNormalizeAffine31 (cfRestoreAffine31 q x)
  rw [cfConfPositiveAffineAct_restore31,cfConfPositiveAffineNormalize_restore31,cfConfPositiveAffineNormalize_restore31]

theorem cfOriginalConfAffineOrbit_iff31 (U V : CFConfPlus31 K b m) :
    (∃ p : CFPositiveAffine31 K, cfConfPositiveAffineAct31 p U = V) ↔
      cfNormalizeAffine31 U = cfNormalizeAffine31 V := by
  constructor
  · rintro ⟨p,rfl⟩
    exact (cfConfPositiveAffineNormalize_act31 p U).symm
  · intro h
    let p : CFPositiveAffine31 K := ⟨U.air 0,U.positive 0⟩
    let q : CFPositiveAffine31 K := ⟨V.air 0,V.positive 0⟩
    have hU : cfRestoreAffine31 p (cfNormalizeAffine31 U) = U :=
      (cfOriginalConfigAffineEquiv31 (K:=K) (b:=b) (m:=m)).symm_apply_apply U
    have hV : cfRestoreAffine31 q (cfNormalizeAffine31 V) = V :=
      (cfOriginalConfigAffineEquiv31 (K:=K) (b:=b) (m:=m)).symm_apply_apply V
    refine ⟨cfConfPositiveAffineBetween31 p q,?_⟩
    calc
      _ = cfConfPositiveAffineAct31 (cfConfPositiveAffineBetween31 p q)
          (cfRestoreAffine31 p (cfNormalizeAffine31 U)) := congrArg _ hU.symm
      _ = cfRestoreAffine31 q (cfNormalizeAffine31 V) := by
        rw [cfConfPositiveAffineAct_restore31,cfConfPositiveAffineBetween_mul31,h]
      _ = V := hV

#print axioms cfConfPositiveAffineBetween_mul31
#print axioms cfConfPositiveAffineAct_restore31
#print axioms cfConfPositiveAffineNormalize_restore31
#print axioms cfConfPositiveAffineNormalize_act31
#print axioms cfOriginalConfAffineOrbit_iff31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
