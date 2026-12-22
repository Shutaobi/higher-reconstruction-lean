import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryOutputD31

/-! One actual fixed-ternary summand, before any cutoff or cancellation.
The current part contains the three constant differential replacements,
two adjacent merges, two endpoints, and t times the actual output shear.
The original previous term is subtracted separately. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

def originalPrismTernaryConstantRow31
    (ad : Adapted T b) (F : DiagonalBar.Prism.Family k (Index k T))
    (i j l m : Bool) (a₀ c₀ e₀ : MatrixBar.L k T) : MatrixBar.L k T :=
  let D := source ad
  let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
  let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
  show MatrixBar.L k T from
    -DiagonalBar.Prism.ev F m [(D.d a₀, l), (c₀, j), (e₀, i)] +
      DiagonalBar.Prism.ev F m [(D.mul Pa c₀, j), (e₀, i)] -
      DiagonalBar.Prism.ev F m [(Pa, l), (D.d c₀, j), (e₀, i)] +
      DiagonalBar.Prism.ev F m [(Pa, l), (D.mul Pc e₀, i)] -
      DiagonalBar.Prism.ev F m [(Pa, l), (Pc, j), (D.d e₀, i)]

theorem originalPrismTernaryInside_constant31
    (ad : Adapted T b) (W : DiagonalBar.Prism.Odd (source ad))
    (F : DiagonalBar.Prism.Family k (Index k T))
    (i j l m : Bool) (a₀ c₀ e₀ : MatrixBar.L k T) :
    DiagonalBar.Prism.inside W false m (DiagonalBar.Prism.ev F m)
      [(a₀, l), (c₀, j), (e₀, i)] =
        originalPrismTernaryConstantRow31 ad F i j l m a₀ c₀ e₀ := by
  simp [DiagonalBar.Prism.inside, originalPrismTernaryConstantRow31, sub_eq_add_neg, add_assoc]

def originalPrismTernaryCurrentSummand31
    (ad : Adapted T b) (W : DiagonalBar.Prism.Odd (source ad)) (p : ℤ)
    (F : DiagonalBar.Prism.Family k (Index k T))
    (i j l m : Bool) (t : k) (a₀ c₀ e₀ : MatrixBar.L k T) : MatrixBar.L k T :=
  let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, l), (c₀, j), (e₀, i)]
  let σ := koszulSign k (p + 1)
  σ • originalPrismTernaryConstantRow31 ad F i j l m a₀ c₀ e₀ +
    σ • DiagonalBar.Prism.front (source ad) p F w -
    DiagonalBar.Prism.back (source ad) F m w +
    t • W.shear m i (DiagonalBar.Prism.ev F m w)

theorem originalPrismNativeTernaryCocycleSummand_encode31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time m t)
    let W := twistOdd ad hx hw
    let n := p + q₁ + q₂ + q₃ - 2
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let e₀ := MatrixBar.encode e
    let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, l), (c₀, j), (e₀, i)]
    let f := fun s => DiagonalBar.Prism.shifted W p (z.co s) m w
    let U := originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e
    MatrixBar.encode (C.d n U) =
      originalPrismTernaryCurrentSummand31 ad W p (z.co r) i j l m t a₀ c₀ e₀ -
        DiagonalBar.Prism.previous f r := by
  intro M C W n a₀ c₀ e₀ w f U
  let σ := koszulSign k (p + 1)
  let F := z.co r
  have hD : MatrixBar.encode (C.d n U) =
      (source ad).d (DiagonalBar.Prism.ev (z.co r) m w) + t • W.shear m i (DiagonalBar.Prism.ev (z.co r) m w) :=
    originalPrismNativeTernaryOutputD_encode31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
  have hCocycle : (source ad).d (DiagonalBar.Prism.ev (z.co r) m w) =
      σ • DiagonalBar.Prism.inside W false m (DiagonalBar.Prism.ev F m) w +
        σ • DiagonalBar.Prism.front (source ad) p F w -
        DiagonalBar.Prism.back (source ad) F m w -
        DiagonalBar.Prism.previous f r := z.cocycle m w r
  have hInside : DiagonalBar.Prism.inside W false m (DiagonalBar.Prism.ev F m) w =
      originalPrismTernaryConstantRow31 ad (z.co r) i j l m a₀ c₀ e₀ :=
    originalPrismTernaryInside_constant31 ad W F i j l m a₀ c₀ e₀
  have hCurrent : originalPrismTernaryCurrentSummand31 ad W p (z.co r) i j l m t a₀ c₀ e₀ =
      σ • originalPrismTernaryConstantRow31 ad (z.co r) i j l m a₀ c₀ e₀ +
        σ • DiagonalBar.Prism.front (source ad) p F w -
        DiagonalBar.Prism.back (source ad) F m w +
        t • W.shear m i (DiagonalBar.Prism.ev (z.co r) m w) := rfl
  rw [hD, hCocycle, hInside, hCurrent]
  abel

#print axioms originalPrismTernaryConstantRow31
#print axioms originalPrismTernaryInside_constant31
#print axioms originalPrismTernaryCurrentSummand31
#print axioms originalPrismNativeTernaryCocycleSummand_encode31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
