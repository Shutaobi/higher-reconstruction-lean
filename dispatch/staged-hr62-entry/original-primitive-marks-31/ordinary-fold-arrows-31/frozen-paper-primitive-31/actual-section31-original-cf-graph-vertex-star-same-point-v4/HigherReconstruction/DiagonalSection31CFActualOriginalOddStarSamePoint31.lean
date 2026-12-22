import HigherReconstruction.DiagonalSection31CFActualOriginalOddGraphPointRow31
import HigherReconstruction.DiagonalSection31CFActualNativeOddGraphRowSum31
import HigherReconstruction.OddRoofEvaluate

/-! The genuine fixed odd CF vertex, as the actual irregularity-free
adic sum of its own Taylor rows, is the original frozen odd graph
correction, not just an arbitrary representative with the same
even restriction. The named even A.5 is used separately for MC. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators



open Finset
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.OddRoof.Taylor.Prism (Adic Reaches atOne reaches_unique oddPoint tail)

def printedCFOriginalOddPointRow31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (f : MvPowerSeries I k) (m : ℕ) : Arrays P :=
  ((Nat.factorial (m+1):k)⁻¹) • Grid.extend hW (printedCFOriginalGridTable31 A o P true)
    (List.replicate (m+1) (1,HigherReconstruction.OddRoof.DiscChart.Weight.source f))

theorem printedCFOriginalOddPointRowTail31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (f : MvPowerSeries I k) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) (m : ℕ) :
    printedCFOriginalOddPointRow31 A o P hW f m ∈ tail P .fixed (W:ℤ) ((m:ℤ)+1) 1 := by
  let x : HigherReconstruction.ContactFormal.Series.Poly k I := HigherReconstruction.OddRoof.DiscChart.Weight.source f
  have hx : x ∈ HigherReconstruction.OddRoof.DiscChart.Weight.Pos k I W 1 :=
    HigherReconstruction.OddRoof.DiscChart.Weight.space_mono
      (show (1:ℤ) ≤ (W:ℤ)-3 by omega) (scalar_depth h3 hf)
  have ht := printedCFOriginalOddGridExtendTail31 A o P hW (Bound.repeat hx (m+1))
  have e : out (List.replicate (m+1) (1,x)) = 1 := out_repeat x (m+1) []
  rw [e,Nat.cast_succ] at ht
  exact Submodule.smul_mem _ _ ht

theorem printedCFOriginalOddPointAdic31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (f : MvPowerSeries I k) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    Adic P .fixed (W:ℤ) 1 (printedCFOriginalOddPointRow31 A o P hW f) :=
  ⟨fun n => HigherReconstruction.OddRoof.Taylor.Prism.tail_mono P
      (show (1:ℤ) ≤ (n:ℤ)+1 by omega) (printedCFOriginalOddPointRowTail31 A o P hW h3 f hf n),
    fun m => ⟨m,fun n hn => HigherReconstruction.OddRoof.Taylor.Prism.tail_mono P
      (show (m:ℤ)+1 ≤ (n:ℤ)+1 by omega) (printedCFOriginalOddPointRowTail31 A o P hW h3 f hf n)⟩⟩

theorem printedCFOriginalOddRowsReachGraph31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (f : MvPowerSeries I k) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    Reaches P .fixed (W:ℤ) 1 (printedCFOriginalOddPointRow31 A o P hW f)
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f)) := by
  let B := printedCFOriginalOddPointRow31 A o P hW f
  let N := ((Cubic.selected A o P).geometry.family P).actual f
  intro m₂
  refine ⟨m₂,fun m hm => ?_⟩
  apply HigherReconstruction.OddRoof.Taylor.Prism.local_tail P
  intro w
  let n := max m w.length
  have he : oddPoint P N w = ∑ i ∈ range n, B i w := by
    rw [printedCFOriginalOddGraphRowSum31 P N w (m:=n)
      (by have hn := le_max_right m w.length; omega)]
    apply sum_congr rfl
    intro i _
    exact (congrFun (printedCFOriginalOddGraphPointRow31 A o P hW h3 f hf i) w).symm
  have ht := HigherReconstruction.OddRoof.Taylor.Prism.partial_diff P
    (a:=B) (j:=.fixed) (M:=(W:ℤ)) (p:=1) (s:=(m₂:ℤ)+1)
    (fun i hi => HigherReconstruction.OddRoof.Taylor.Prism.tail_mono P
      (show (m₂:ℤ)+1 ≤ (i:ℤ)+1 by omega) (printedCFOriginalOddPointRowTail31 A o P hW h3 f hf i))
    (show m ≤ n from le_max_left _ _)
  let L : Arrays P →ₗ[k] Letters k (E P) := LinearMap.proj w
  have hn : (∑ i ∈ range n, B i) w = ∑ i ∈ range n, B i w := by
    change L (∑ i ∈ range n, B i) = ∑ i ∈ range n, L (B i)
    exact map_sum L _ _
  refine ⟨_,ht,?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,he,hn]

theorem printedCFOriginalOddStarSamePoint31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (f : MvPowerSeries I k) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    atOne P (j:=.fixed) (M:=(W:ℤ)) (p:=1)
      ⟨printedCFOriginalOddPointRow31 A o P hW f,printedCFOriginalOddPointAdic31 A o P hW h3 f hf⟩ =
      oddPoint P (((Cubic.selected A o P).geometry.family P).actual f) :=
  reaches_unique P (HigherReconstruction.OddRoof.Taylor.Prism.atOne_spec P _).2
    (printedCFOriginalOddRowsReachGraph31 A o P hW h3 f hf)

#print axioms printedCFOriginalOddPointRowTail31
#print axioms printedCFOriginalOddPointAdic31
#print axioms printedCFOriginalOddRowsReachGraph31
#print axioms printedCFOriginalOddStarSamePoint31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
