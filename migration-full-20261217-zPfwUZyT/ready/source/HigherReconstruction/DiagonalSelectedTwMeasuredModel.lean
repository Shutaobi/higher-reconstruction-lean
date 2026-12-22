import HigherReconstruction.DiagonalSelectedTwExactPrinted
import HigherReconstruction.DiagonalSelectedTwAllCM
import HigherReconstruction.DiagonalSelectedTwLiteralEntry

/-! Theorem 2.1 on two original enhancements with their ordinary
module images. Dimension governs both the CM hypothesis and the exact
side on which new hyperbolic pairs can occur. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived
open PointRecovery PointRecovery.Morita BRTV
open HHPrimitive
open ResidueDual.Node.Chart (Equation Morse)
open PrimeGrowth.Hypersurface
open HigherReconstruction.Periodic FiniteQuotient FiniteQuotient.Recognition.Periodic
open PeifferBar.Adjoined.Modifying PeifferBar.Adjoined.Modifying.OneCurve.Four
open scoped Classical
universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l] [Uncountable h]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type z} [Field K] [LinearOrder K]
  {R S : Type} [CommRing R] [CommRing S]
  [_root_.Algebra k R] [_root_.Algebra k S] [IsLocalRing R] [IsLocalRing S]
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 275000
set_option maxRecDepth 16000

structure MeasuredModel (E : Equation k I R) (d : ℕ) where
  sg : Cat.World.{0,1} k
  Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], sg.O
  p : Models E sg Γ
  image : ExactImage R sg.G Γ
  dimension : Dimension R d
  depth : Depth.AtLeast R R d
  fill : sg.G.Fill
  bw : AllCM.Buchweitz sg Γ d
  classification : AllCM.Classification bw.C

variable {E : Equation k I R} {F : Equation k J S} {m n : ℕ}

def MeasuredModel.reps (a : MeasuredModel E m) (sign : a.sg.B.ConeConvention) : Representatives a.p.singular :=
  letI : IsNoetherianRing R := (Fibre.ofEquiv E.coords).noetherian
  a.p.chosenReps a.image sign a.depth
    (a.bw.classified a.p a.depth a.fill a.classification)

theorem all_ordinary (a : MeasuredModel E m) (b : MeasuredModel F n)
    (M : Morse k) (src : a.p.Normalization M) (tgt : b.p.Normalization M)
    (pv : Koszul (Fibre.ofEquiv E.coords) a.p.singular)
    (qv : Koszul (Fibre.ofEquiv F.coords) b.p.singular)
    (roots : Block.RootCondition k) (d : Data E F M a.p.singular h l K)
    (geo : GeometricAt k) (kn : Hyperbolic.Periodicity k) :
    let Z := a.p.singular
    let W := b.p.singular
    let c₁ := Nonempty (OnPerfect W.supported Z.supported)
    let c₂ := E.OriginalProfile F M
    let c₃ := E.AtDimensions F m n
    let c₄ := Nonempty (OnPerfect W.model Z.model)
    (c₁ ↔ c₂) ∧ (c₂ ↔ c₃) ∧ (c₃ ↔ c₄) ∧ (c₄ ↔ c₁) ∧
      (c₁ → E.MinimalContact F M) ∧
      (m=n → (c₁ ↔ Nonempty (R ≃ₐ[k] S)) ∧ (c₄ ↔ Contact E.F F.F)) :=
  printed_at E F M (a.p.adjusted_source M src) (b.p.adjusted_source M tgt)
    (a.p.full_source pv) (b.p.full_source qv) roots d geo kn
    (a.reps src.cones) (b.reps tgt.cones) a.dimension b.dimension

#print axioms MeasuredModel.reps
#print axioms all_ordinary
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived
end
