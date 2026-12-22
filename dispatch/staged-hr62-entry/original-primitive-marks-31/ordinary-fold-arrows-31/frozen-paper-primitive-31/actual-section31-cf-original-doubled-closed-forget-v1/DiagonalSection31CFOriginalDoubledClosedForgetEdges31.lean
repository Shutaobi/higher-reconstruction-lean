import HigherReconstruction.DiagonalSection31CFOriginalDoubledClosedForget31

/-! The two actual ambit spaces retained by an original labelled edge:
ordered aerial pairs and the real target pair. These maps literally
extend the checked original open forgetting maps on the doubled closure. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

variable {b m : ℕ}

def cf31DoubleAerialClosedForget (G : Graph b m) (e : Slot b m)
    (j : Fin (b+1)) (h : G.dst e = Sum.inl j) :
    cf31OriginalOrderedDoubledClosure b m → cf31OriginalOrderedDoubledClosure 1 0 :=
  cf31DoubleClosedForget (cf31DoubleAerialOpenLabels G e j)
    (cf31DoubleAerialOpenLabels_injective G e j h)
    (cf31ForgetAerialConfig G e j h) (cf31DoubleAerialOpenCoordinates_sameForget G e j h)

theorem cf31DoubleAerialClosedForget_continuous31 (G : Graph b m) (e : Slot b m)
    (j : Fin (b+1)) (h : G.dst e = Sum.inl j) :
    Continuous (cf31DoubleAerialClosedForget G e j h) :=
  cf31DoubleClosedForget_continuous31 _ _ _ _

theorem cf31DoubleAerialClosedForget_onInterior31 (G : Graph b m) (e : Slot b m)
    (j : Fin (b+1)) (h : G.dst e = Sum.inl j) (U : CFConfPlus31 ℝ b m) :
    cf31DoubleAerialClosedForget G e j h (cf31OriginalDoubledInteriorPoint U) =
      cf31OriginalDoubledInteriorPoint (cf31ForgetAerialConfig G e j h U) :=
  cf31DoubleClosedForget_onInterior31 _ _ _ _ U

def cf31DoubleGroundClosedForget (G : Graph b m) (e : Slot b m) (j : Fin m) :
    cf31OriginalOrderedDoubledClosure b m → cf31OriginalOrderedDoubledClosure 0 1 :=
  cf31DoubleClosedForget (cf31DoubleGroundOpenLabels G e j)
    (cf31DoubleGroundOpenLabels_injective G e j)
    (cf31ForgetGroundConfig G e j) (cf31DoubleGroundOpenCoordinates_sameForget G e j)

theorem cf31DoubleGroundClosedForget_continuous31 (G : Graph b m) (e : Slot b m)
    (j : Fin m) :
    Continuous (cf31DoubleGroundClosedForget G e j) :=
  cf31DoubleClosedForget_continuous31 _ _ _ _

theorem cf31DoubleGroundClosedForget_onInterior31 (G : Graph b m) (e : Slot b m)
    (j : Fin m) (U : CFConfPlus31 ℝ b m) :
    cf31DoubleGroundClosedForget G e j (cf31OriginalDoubledInteriorPoint U) =
      cf31OriginalDoubledInteriorPoint (cf31ForgetGroundConfig G e j U) :=
  cf31DoubleClosedForget_onInterior31 _ _ _ _ U

#print axioms cf31DoubleAerialClosedForget_continuous31
#print axioms cf31DoubleAerialClosedForget_onInterior31
#print axioms cf31DoubleGroundClosedForget_continuous31
#print axioms cf31DoubleGroundClosedForget_onInterior31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
