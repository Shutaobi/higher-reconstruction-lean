import HigherReconstruction.DiagonalSection31CFOriginalDoubledOpenReads31
import HigherReconstruction.DiagonalSection31CFPrintedEdgeCirclePullback31

/-! The two labelled coordinate families of Kontsevich's doubled model,
on the same ordered open configuration. The ratio L/M is written in its
compact interval coordinate L/(L+M); L and M are the two actual Euclidean
lengths. No quotient descent, dense inclusion, or closure is used here. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

abbrev CFDoubleOpenPair31 (b m : ℕ) :=
  {p : CFDoubleLabels31 b m × CFDoubleLabels31 b m // p.1 ≠ p.2}

abbrev CFDoubleOpenCoordinates31 (b m : ℕ) :=
  (CFDoubleOpenPair31 b m → ℝ × ℝ) × (CFDoubleOpenPair31 b m → CFDoubleOpenPair31 b m → ℝ)

variable {b m c n : ℕ}

def cf31DoubleOpenGap (U : CFConfPlus31 ℝ b m) (p : CFDoubleOpenPair31 b m) : ℝ × ℝ :=
  cf31DoubleOpenPoint U p.val.1 - cf31DoubleOpenPoint U p.val.2

def cf31DoubleOpenReparamRatio (d₀ d₁ : ℝ × ℝ) : ℝ :=
  let L := Real.sqrt (radius d₀)
  let M := Real.sqrt (radius d₁)
  L / (L + M)

def cf31DoubleOpenCoordinates (U : CFConfPlus31 ℝ b m) : CFDoubleOpenCoordinates31 b m :=
  (fun p => cf31UnitPhase (cf31DoubleOpenGap U p),
    fun p q => cf31DoubleOpenReparamRatio (cf31DoubleOpenGap U p) (cf31DoubleOpenGap U q))

def cf31DoubleOpenPairMap (σ : CFDoubleLabels31 c n → CFDoubleLabels31 b m)
    (hσ : Function.Injective σ) (p : CFDoubleOpenPair31 c n) : CFDoubleOpenPair31 b m :=
  ⟨(σ p.val.1, σ p.val.2), fun h => p.property (hσ h)⟩

def cf31DoubleOpenCoordinates_restrict (σ : CFDoubleLabels31 c n → CFDoubleLabels31 b m)
    (hσ : Function.Injective σ) (D : CFDoubleOpenCoordinates31 b m) :
    CFDoubleOpenCoordinates31 c n :=
  (fun p => D.1 (cf31DoubleOpenPairMap σ hσ p),
    fun p q => D.2 (cf31DoubleOpenPairMap σ hσ p) (cf31DoubleOpenPairMap σ hσ q))

private theorem cf31DoubleOpenCoordinates_of_pointRead (U : CFConfPlus31 ℝ b m)
    (V : CFConfPlus31 ℝ c n) (σ : CFDoubleLabels31 c n → CFDoubleLabels31 b m)
    (hσ : Function.Injective σ) (h : ∀ j, cf31DoubleOpenPoint V j = cf31DoubleOpenPoint U (σ j)) :
    cf31DoubleOpenCoordinates V =
      cf31DoubleOpenCoordinates_restrict σ hσ (cf31DoubleOpenCoordinates U) := by
  have hgap (p : CFDoubleOpenPair31 c n) :
      cf31DoubleOpenGap V p = cf31DoubleOpenGap U (cf31DoubleOpenPairMap σ hσ p) := by
    change cf31DoubleOpenPoint V p.val.1 - cf31DoubleOpenPoint V p.val.2 =
      cf31DoubleOpenPoint U (σ p.val.1) - cf31DoubleOpenPoint U (σ p.val.2)
    rw [h p.val.1, h p.val.2]
  apply Prod.ext
  · funext p
    change cf31UnitPhase (cf31DoubleOpenGap V p) =
      cf31UnitPhase (cf31DoubleOpenGap U (cf31DoubleOpenPairMap σ hσ p))
    rw [hgap p]
  · funext p q
    change cf31DoubleOpenReparamRatio (cf31DoubleOpenGap V p) (cf31DoubleOpenGap V q) =
      cf31DoubleOpenReparamRatio (cf31DoubleOpenGap U (cf31DoubleOpenPairMap σ hσ p))
        (cf31DoubleOpenGap U (cf31DoubleOpenPairMap σ hσ q))
    rw [hgap p, hgap q]

theorem cf31DoubleAerialOpenCoordinates_sameForget (G : Graph b m) (e : Slot b m)
    (j : Fin (b+1)) (h : G.dst e = Sum.inl j) (U : CFConfPlus31 ℝ b m) :
    cf31DoubleOpenCoordinates (cf31ForgetAerialConfig G e j h U) =
      cf31DoubleOpenCoordinates_restrict (cf31DoubleAerialOpenLabels G e j)
        (cf31DoubleAerialOpenLabels_injective G e j h) (cf31DoubleOpenCoordinates U) :=
  cf31DoubleOpenCoordinates_of_pointRead U (cf31ForgetAerialConfig G e j h U)
    (cf31DoubleAerialOpenLabels G e j) (cf31DoubleAerialOpenLabels_injective G e j h)
    (cf31DoubleAerialOpenPoint_read G e j h U)

theorem cf31DoubleGroundOpenCoordinates_sameForget (G : Graph b m) (e : Slot b m)
    (j : Fin m) (U : CFConfPlus31 ℝ b m) :
    cf31DoubleOpenCoordinates (cf31ForgetGroundConfig G e j U) =
      cf31DoubleOpenCoordinates_restrict (cf31DoubleGroundOpenLabels G e j)
        (cf31DoubleGroundOpenLabels_injective G e j) (cf31DoubleOpenCoordinates U) :=
  cf31DoubleOpenCoordinates_of_pointRead U (cf31ForgetGroundConfig G e j U)
    (cf31DoubleGroundOpenLabels G e j) (cf31DoubleGroundOpenLabels_injective G e j)
    (cf31DoubleGroundOpenPoint_read G e j U)

#print axioms cf31DoubleAerialOpenCoordinates_sameForget
#print axioms cf31DoubleGroundOpenCoordinates_sameForget
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
