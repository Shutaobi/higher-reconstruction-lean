import HigherReconstruction.DiagonalSection31CFOriginalLabelledOrbitForget31
import HigherReconstruction.HRMarkedCFOriginalAffineOrbitHomeomorphism31

/-! The two literal open orbit-forgetting maps agree with coordinate
restriction and take the quotient topology continuously. This identifies
the domains of the cited smooth compact maps, without presuming any of
those compact maps or any compact extension of the forms. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
variable {b m : ℕ}

omit [IsStrictOrderedRing K] in
theorem cf31ForgetAerialConfig_continuous (G : Graph b m) (e : Slot b m) (j : Fin (b+1))
    (h : G.dst e = Sum.inl j) : Continuous (cf31ForgetAerialConfig (K:=K) G e j h) := by
  apply continuous_induced_rng.mpr
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    fin_cases i
    · exact cfConfPlusAir_continuous31 (G.src e)
    · exact cfConfPlusAir_continuous31 j
  · apply continuous_pi
    intro i
    exact Fin.elim0 i

omit [IsStrictOrderedRing K] in
theorem cf31ForgetGroundConfig_continuous (G : Graph b m) (e : Slot b m) (j : Fin m) :
    Continuous (cf31ForgetGroundConfig (K:=K) G e j) := by
  apply continuous_induced_rng.mpr
  apply Continuous.prodMk
  · apply continuous_pi
    intro _
    exact cfConfPlusAir_continuous31 (G.src e)
  · apply continuous_pi
    intro _
    exact cfConfPlusReal_continuous31 j

theorem cf31ForgetAerialOrbit_continuous (G : Graph b m) (e : Slot b m) (j : Fin (b+1))
    (h : G.dst e = Sum.inl j) : Continuous (cf31ForgetAerialOrbit (K:=K) G e j h) := by
  unfold cf31ForgetAerialOrbit
  exact ((continuous_quotient_mk' (s:=cfOriginalConfAffineSetoid31 (K:=K) (b:=1) (m:=0))).comp
    (cf31ForgetAerialConfig_continuous G e j h)).quotient_lift _

theorem cf31ForgetGroundOrbit_continuous (G : Graph b m) (e : Slot b m) (j : Fin m) :
    Continuous (cf31ForgetGroundOrbit (K:=K) G e j) := by
  unfold cf31ForgetGroundOrbit
  exact ((continuous_quotient_mk' (s:=cfOriginalConfAffineSetoid31 (K:=K) (b:=0) (m:=1))).comp
    (cf31ForgetGroundConfig_continuous G e j)).quotient_lift _

#print axioms cf31ForgetAerialConfig_continuous
#print axioms cf31ForgetGroundConfig_continuous
#print axioms cf31ForgetAerialOrbit_continuous
#print axioms cf31ForgetGroundOrbit_continuous
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
