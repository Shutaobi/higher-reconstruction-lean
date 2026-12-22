import HigherReconstruction.HHBarKoszulSlice
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
/-! Degree-faithfulness and a genuine linear equivalence onto the
integer dg model, not merely a comparison on H. -/

theorem read_same (hx : wt n x) (e : q%2 = n%2) :
    read k I q (write n x hx) = uPow k I ((q-n)/2) • x := by
  have eq := read_shift (n:=n) ((q-n)/2) (write n x hx)
  rw [show 2*((q-n)/2)+n=q by omega,read_write] at eq
  exact eq

theorem read_vanish (z : Letters k (Label k I)) (e : read k I n z = 0) :
    cellAt n ((coords k I).symm z) = 0 := by
  change uPow k I (n/2) • cellAt n ((coords k I).symm z) = 0 at e
  have t := congrArg (fun y : ordinary k I => uPow k I (-(n/2)) • y) e
  simpa only [period_smul,neg_add_cancel,period_zero,one_smul,smul_zero] using t

theorem read_vanish_both (z : Letters k (Label k I))
    (h : read k I n z = 0) (t : read k I (n-1) z = 0) : z = 0 := by
  have h₁ := read_vanish z h
  have h₂ := read_vanish z t
  apply (coords k I).symm.injective
  rw [map_zero]
  by_cases hn : n%2=0
  · have he : (n-1)%2≠0 := by omega
    simp only [cellAt, if_pos hn, if_neg he] at h₁ h₂
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  · have he : (n-1)%2=0 := by omega
    simp only [cellAt, if_neg hn, if_pos he] at h₁ h₂
    exact Prod.ext (Subtype.ext h₂) (Subtype.ext h₁)

theorem read_vanish_one (z : Letters k (Label k I))
    (hz : z ∈ Bucket k false g (n-1)) (h : read k I n z = 0) : z = 0 := by
  have h₁ := read_vanish z h
  have h₂ := (coords_grade n ((coords k I).symm z)).mp (by simpa using hz)
  apply (coords k I).symm.injective
  rw [map_zero]
  by_cases hn : n%2=0
  · simp only [cellAt, if_pos hn] at h₁
    exact Prod.ext (Subtype.ext h₁) (h₂.1 hn)
  · simp only [cellAt, if_neg hn] at h₁
    exact Prod.ext (h₂.2 hn) (Subtype.ext h₁)

def read₀ (k I : Type*) [Field k] [Fintype I] [DecidableEq I] (n : ℤ) :
    Letters k (Label k I) →ₗ[k] Cell k I n where
  toFun z := ⟨read k I n z,read_grade n z⟩
  map_add' x y := Subtype.ext (map_add (read k I n) x y)
  map_smul' a x := Subtype.ext (map_smul (read k I n) a x)

def value (b : I → P k I) : ∀ (d : Bool) (n : ℤ), Letters k (Label k I) →ₗ[k]
    (model b d).c.X n
  | false, n => read₀ k I n
  | true, n => (read₀ k I n).prod (read₀ k I (n-1))

theorem value_inj (b : I → P k I) (d : Bool) (n : ℤ)
    {x : Letters k (Label k I)} (hx : x ∈ Bucket k d g (n-1))
    (e : value b d n x = 0) : x = 0 := by
  cases d
  · exact read_vanish_one x hx (congrArg Subtype.val e)
  · exact read_vanish_both (n:=n) x
      (congrArg (fun z : Square.Row b n => z.1.val) e)
      (congrArg (fun z : Square.Row b n => z.2.val) e)

theorem value_onto (b : I → P k I) (d : Bool) (n : ℤ)
    (x : (model b d).c.X n) : ∃ z ∈ Bucket k d g (n-1), value b d n z = x := by
  cases d
  · exact ⟨_,write_grade x.property,Subtype.ext (read_write x.property)⟩
  · let a := write n x.1.val x.1.property
    let c := write (n-1) x.2.val x.2.property
    refine ⟨a+c,Unfold.bucket_iff.mpr (by
      intro i _
      simp [Unfold.step,Int.ModEq]),Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change read k I n (a+c) = x.1.val
      unfold a c
      rw [map_add,read_write x.1.property,read_zero (q:=n) x.2.property (by omega), add_zero]
    · change read k I (n-1) (a+c) = x.2.val
      unfold a c
      rw [map_add,read_write x.2.property,read_zero (q:=n-1) x.1.property (by omega), zero_add]

#print axioms value_inj
#print axioms value_onto
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
