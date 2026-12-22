import HigherReconstruction.DiagonalSection31CFOriginalLabelledOpenForget31

/-! The edge's open forgetting map is defined on the same original
positive-affine orbit quotient, not on adapted representatives. The
coordinate constructors are algebraic; the applications specialize to ℝ. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {b m : ℕ}

abbrev cf31OriginalOpenOrbitOver (K : Type z) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (b m : ℕ) :=
  Quotient (cfOriginalConfAffineSetoid31 (K:=K) (b:=b) (m:=m))

def cf31ForgetAerialOrbit (G : Graph b m) (e : Slot b m) (j : Fin (b+1))
    (h : G.dst e = Sum.inl j) :
    cf31OriginalOpenOrbitOver K b m → cf31OriginalOpenOrbitOver K 1 0 :=
  Quotient.lift
    (fun U => Quotient.mk _ (cf31ForgetAerialConfig G e j h U))
    (by
      intro U V hv
      change (∃ p : CFPositiveAffine31 K, cfConfPositiveAffineAct31 p U = V) at hv
      obtain ⟨p, hp⟩ := hv
      apply Quotient.sound
      change ∃ p : CFPositiveAffine31 K,
        cfConfPositiveAffineAct31 p (cf31ForgetAerialConfig G e j h U) =
          cf31ForgetAerialConfig G e j h V
      exact ⟨p, (cf31ForgetAerialConfig_act G e j h p U).symm.trans
        (congrArg (cf31ForgetAerialConfig G e j h) hp)⟩)

def cf31ForgetGroundOrbit (G : Graph b m) (e : Slot b m) (j : Fin m) :
    cf31OriginalOpenOrbitOver K b m → cf31OriginalOpenOrbitOver K 0 1 :=
  Quotient.lift
    (fun U => Quotient.mk _ (cf31ForgetGroundConfig G e j U))
    (by
      intro U V hv
      change (∃ p : CFPositiveAffine31 K, cfConfPositiveAffineAct31 p U = V) at hv
      obtain ⟨p, hp⟩ := hv
      apply Quotient.sound
      change ∃ p : CFPositiveAffine31 K,
        cfConfPositiveAffineAct31 p (cf31ForgetGroundConfig G e j U) =
          cf31ForgetGroundConfig G e j V
      exact ⟨p, (cf31ForgetGroundConfig_act G e j p U).symm.trans
        (congrArg (cf31ForgetGroundConfig G e j) hp)⟩)

theorem cf31ForgetAerialOrbit_mk (G : Graph b m) (e : Slot b m) (j : Fin (b+1))
    (h : G.dst e = Sum.inl j) (U : CFConfPlus31 K b m) :
    cf31ForgetAerialOrbit G e j h (Quotient.mk _ U) =
      Quotient.mk _ (cf31ForgetAerialConfig G e j h U) := rfl

theorem cf31ForgetGroundOrbit_mk (G : Graph b m) (e : Slot b m) (j : Fin m)
    (U : CFConfPlus31 K b m) :
    cf31ForgetGroundOrbit G e j (Quotient.mk _ U) =
      Quotient.mk _ (cf31ForgetGroundConfig G e j U) := rfl

#print axioms cf31ForgetAerialOrbit
#print axioms cf31ForgetGroundOrbit
#print axioms cf31ForgetAerialOrbit_mk
#print axioms cf31ForgetGroundOrbit_mk
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
