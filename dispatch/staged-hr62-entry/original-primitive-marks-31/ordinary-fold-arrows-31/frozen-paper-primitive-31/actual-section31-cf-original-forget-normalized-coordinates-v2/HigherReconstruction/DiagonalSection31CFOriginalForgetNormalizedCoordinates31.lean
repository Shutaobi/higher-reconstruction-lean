import HigherReconstruction.DiagonalSection31CFOriginalLabelledOrbitForget31
import Mathlib.Data.Real.Basic

/-! The two open labelled forgetting maps, expressed in the two original
first-aerial-i charts.  The denominator is the actual height of the
chosen source of the edge, not of a new marked vertex. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
variable {b m : ℕ}

def cf31ForgetAerialAmbient (G : Graph b m) (e : Slot b m)
    (j : Fin (b+1)) (x : Chart ℝ b m) : Chart ℝ 1 0
  | .inl (_,false) => ((aerial x j).1-(aerial x (G.src e)).1)/(aerial x (G.src e)).2
  | .inl (_,true) => (aerial x j).2/(aerial x (G.src e)).2
  | .inr i => Fin.elim0 i

def cf31ForgetGroundAmbient (G : Graph b m) (e : Slot b m)
    (j : Fin m) (x : Chart ℝ b m) : Chart ℝ 0 1
  | .inl (i,_) => Fin.elim0 i
  | .inr _ => (x (.inr j)-(aerial x (G.src e)).1)/(aerial x (G.src e)).2

private theorem cf31UnitSection_air (x : OpenChart ℝ b m) (i : Fin (b+1)) :
    (cfRestoreAffine31 (K:=ℝ) ⟨(0,1),zero_lt_one⟩ x).air i = aerial x.val i := by
  change cfAffinePoint31 0 1 (aerial x.val i) = _
  apply Prod.ext
  · change (0:ℝ)+1*(aerial x.val i).1 = _
    rw [one_mul,zero_add]
  · change (1:ℝ)*(aerial x.val i).2 = _
    rw [one_mul]

private theorem cf31UnitSection_real (x : OpenChart ℝ b m) (i : Fin m) :
    (cfRestoreAffine31 (K:=ℝ) ⟨(0,1),zero_lt_one⟩ x).real i = x.val (.inr i) := by
  change (0:ℝ)+1*x.val (.inr i) = _
  rw [one_mul,zero_add]

theorem cf31ForgetAerial_normalized_read (G : Graph b m) (e : Slot b m)
    (j : Fin (b+1)) (h : G.dst e = Sum.inl j) (x : OpenChart ℝ b m) :
    (cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=1) (m:=0)
      (cf31ForgetAerialOrbit G e j h
        ((cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=b) (m:=m)).symm x))).val =
      cf31ForgetAerialAmbient G e j x.val := by
  let U : CFConfPlus31 ℝ b m :=
    cfRestoreAffine31 (K:=ℝ) ⟨(0,1),zero_lt_one⟩ x
  change (cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=1) (m:=0)
    (cf31ForgetAerialOrbit G e j h (Quotient.mk _ U))).val = _
  rw [cf31ForgetAerialOrbit_mk,cfOriginalConfAffineOrbit_read31]
  change cfNormalizeAffineRaw31 (cf31ForgetAerialConfig G e j h U) = _
  funext c
  rcases c with ⟨i,t⟩ | i
  · have p (r : Fin (b+1)) : U.air r = aerial x.val r := cf31UnitSection_air x r
    cases t
    · change ((U.air j).1-(U.air (G.src e)).1)/(U.air (G.src e)).2 =
        ((aerial x.val j).1-(aerial x.val (G.src e)).1)/(aerial x.val (G.src e)).2
      simp only [p]
    · change (U.air j).2/(U.air (G.src e)).2 =
        (aerial x.val j).2/(aerial x.val (G.src e)).2
      simp only [p]
  · exact Fin.elim0 i

theorem cf31ForgetGround_normalized_read (G : Graph b m) (e : Slot b m)
    (j : Fin m) (x : OpenChart ℝ b m) :
    (cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=0) (m:=1)
      (cf31ForgetGroundOrbit G e j
        ((cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=b) (m:=m)).symm x))).val =
      cf31ForgetGroundAmbient G e j x.val := by
  let U : CFConfPlus31 ℝ b m :=
    cfRestoreAffine31 (K:=ℝ) ⟨(0,1),zero_lt_one⟩ x
  change (cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=0) (m:=1)
    (cf31ForgetGroundOrbit G e j (Quotient.mk _ U))).val = _
  rw [cf31ForgetGroundOrbit_mk,cfOriginalConfAffineOrbit_read31]
  change cfNormalizeAffineRaw31 (cf31ForgetGroundConfig G e j U) = _
  funext c
  rcases c with ⟨i,_⟩ | i
  · exact Fin.elim0 i
  · have p : U.air (G.src e) = aerial x.val (G.src e) := cf31UnitSection_air x _
    have q : U.real j = x.val (.inr j) := cf31UnitSection_real x _
    change (U.real j-(U.air (G.src e)).1)/(U.air (G.src e)).2 =
      (x.val (.inr j)-(aerial x.val (G.src e)).1)/(aerial x.val (G.src e)).2
    rw [p,q]

#print axioms cf31ForgetAerial_normalized_read
#print axioms cf31ForgetGround_normalized_read
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
