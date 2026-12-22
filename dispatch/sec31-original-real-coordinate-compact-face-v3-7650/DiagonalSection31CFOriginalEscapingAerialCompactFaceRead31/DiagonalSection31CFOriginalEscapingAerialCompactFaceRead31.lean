import HigherReconstruction.DiagonalSection31CFOriginalEscapingAerialTangentFace31

/-! To use the escaping-edge computation in Stokes, it is enough to
identify the actual compact edge phase on each tangent curve *in the
same real face*. The equality is a restriction of the compact
forgetful map; this file does not supply that map or a full normal
derivative. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
namespace Star.StarCluster.Index
open scoped Topology
variable {b m s l : ℕ}

/-- If the pullback of the actual compact edge phase has the same
germ on the real face as the verified escaping phase, its Stokes row
is zero. In particular one does not assume the row is zero. -/
theorem cf31EscapingAerial_compactFaceCircle_zero (C : Index m s l)
    (x : OpenChart ℝ b (l+1)) (i : Fin (b+1)) (v : Chart ℝ b (l+1))
    (Θ : (ℝ × Chart ℝ b (l+1)) → ℝ × ℝ)
    (hΘ : DifferentiableAt ℝ Θ ((0:ℝ),x.val))
    (hre :
      (fun t : ℝ => Θ (0,x.val+t • v)) =ᶠ[𝓝 (0:ℝ)]
      fun t : ℝ =>
        cf31HarmonicPairPhase (C.cf31EscapingAerialSource (x.val+t • v) i 0) ((0:ℝ),1)) :
    cf31CircleForm (Θ ((0:ℝ),x.val)) (fderiv ℝ Θ ((0:ℝ),x.val) ((0:ℝ),v)) = 0 := by
  have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using HasDerivAt.smul_const (hasDerivAt_id' (0:ℝ)) v
  have hg : HasDerivAt (fun t : ℝ => ((0:ℝ),x.val+t • v)) ((0:ℝ),v) 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk ((hasDerivAt_const_add_iff x.val).mpr hl)
  have hx : ((0:ℝ),x.val) = ((0:ℝ),x.val+(0:ℝ) • v) := by
    rw [zero_smul, add_zero]
  have hchain : HasDerivAt (fun t : ℝ => Θ (0,x.val+t • v))
      (fderiv ℝ Θ ((0:ℝ),x.val) ((0:ℝ),v)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hΘ.hasFDerivAt hg hx
  have hc : HasDerivAt (fun _ : ℝ => ((1,0) : ℝ × ℝ)) (0 : ℝ × ℝ) (0 : ℝ) :=
    hasDerivAt_const (0 : ℝ) ((1,0) : ℝ × ℝ)
  have hsame : (fun t : ℝ => Θ (0,x.val+t • v)) =ᶠ[𝓝 (0:ℝ)] (fun _ : ℝ => ((1:ℝ),0)) :=
    hre.trans (Filter.Eventually.of_forall fun t =>
      C.cf31EscapingAerialPhase_atFace (x.val+t • v) i)
  have hd := hc.congr_of_eventuallyEq hsame
  have e := hchain.unique hd
  rw [e]
  change _ * (0:ℝ) - _ * (0:ℝ) = 0
  rw [mul_zero,mul_zero,sub_self]

#print axioms cf31EscapingAerial_compactFaceCircle_zero
end Star.StarCluster.Index
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
