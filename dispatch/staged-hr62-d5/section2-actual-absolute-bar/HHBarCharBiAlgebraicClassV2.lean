import HigherReconstruction.HHBarCharBiAlgebraicMap
import HigherReconstruction.HHBarCharBiCochainLinearity

/-! Descent from the literal algebraic Hochschild cochains to the
cohomology of the same restricted bimodule maps. In particular the
existing cocycle-by-cocycle lift now respects Hochschild boundaries. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open DiagonalEnriched DiagonalOrdinary.Biaction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open DiagonalRegularCoefficients FormalCoordinateErasure FormalSeriesPartial
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (markedTest algebraicCoeval algebraicCoeval_add algebraicCoeval_smul)

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {b : I → P k I} {T : Finset I} (ad : Adapted T b)
  {F : P k I} (hb : Splits F b)

abbrev algebraicHomComplex := maps (algebraicBarSource ad) (algebraicBarTarget ad hb)

def algebraicCochainLinear (p : ℤ) :
    forms k (g (k:=k) (T:=T)) p →ₗ[k] (algebraicHomComplex ad hb).X (p+1) where
  toFun z := algebraicMap ad hb (show HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z.val from z.property)
  map_add' x y := by
    apply graded_ext
    intro X q t e v
    cases X
    apply Subtype.ext
    change decode k T (algebraicCoeval (source ad) p (x.val+y.val) v.val) =
      decode k T (algebraicCoeval (source ad) p x.val v.val) +
      decode k T (algebraicCoeval (source ad) p y.val v.val)
    rw [algebraicCoeval_add (source ad) p x.val y.val v.property.1,map_add]
  map_smul' r x := by
    apply graded_ext
    intro X q t e v
    cases X
    apply Subtype.ext
    change decode k T (algebraicCoeval (source ad) p (r • x.val) v.val) =
      baseSpec (constantMap k I r) • decode k T (algebraicCoeval (source ad) p x.val v.val)
    rw [algebraicCoeval_smul (source ad) p r x.val v.property.1,map_smul,baseSpec_k]
    rfl

def algebraicCycleMap (p : ℤ) :
    (source ad).bar.cycles p →ₗ[k] cycles (algebraicHomComplex ad hb) (p+1) where
  toFun z := (toTarget ad (markedTest z)).asCycle hb (incl_inj ad)
  map_add' x y := by
    apply Subtype.ext
    change (toTarget ad (markedTest (x+y))).asMap hb (incl_inj ad) =
      (toTarget ad (markedTest x)).asMap hb (incl_inj ad) +
      (toTarget ad (markedTest y)).asMap hb (incl_inj ad)
    rw [← algebraicMap_cycle,← algebraicMap_cycle,← algebraicMap_cycle]
    exact map_add (algebraicCochainLinear ad hb p)
      ⟨x.val,x.property.1⟩ ⟨y.val,y.property.1⟩
  map_smul' r x := by
    apply Subtype.ext
    change (toTarget ad (markedTest (r • x))).asMap hb (incl_inj ad) =
      r • (toTarget ad (markedTest x)).asMap hb (incl_inj ad)
    rw [← algebraicMap_cycle,← algebraicMap_cycle]
    exact map_smul (algebraicCochainLinear ad hb p) r
      ⟨x.val,x.property.1⟩

theorem algebraicCycleMap_boundary {p : ℤ} (z : (source ad).bar.cycles p)
    (hz : z ∈ (source ad).bar.boundaries p) :
    algebraicCycleMap ad hb p z ∈ exacts (algebraicHomComplex ad hb) (p+1) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, p=n+1 := ⟨p-1,by omega⟩
  have hz0 : (source ad).bar.cls (n+1) z = 0 :=
    Submodule.Quotient.mk_eq_zero.mpr hz
  obtain ⟨x,hx,he⟩ := ((source ad).bar.cls_zero z).mp hz0
  rw [show n+1-1=n by omega] at hx he
  have hcycle : (source ad).bar.diff n x ∈ (source ad).bar.cycles (n+1) :=
    ⟨(source ad).bar.diff_form hx,(source ad).bar.diff_square n x⟩
  let w : (source ad).bar.cycles (n+1) := ⟨_,hcycle⟩
  have ew : w = z := Subtype.ext he
  change (algebraicCycleMap ad hb (n+1) z).val ∈ boundaries (algebraicHomComplex ad hb) ((n+1)+1)
  refine (boundary_at _).mpr ⟨-algebraicMap ad hb hx,?_⟩
  rw [map_neg,algebraicMap_d,neg_neg,← ew]
  exact algebraicMap_cycle ad hb w

def algebraicToBimodule (p : ℤ) :
    (source ad).bar.HH p →ₗ[k] H (algebraicHomComplex ad hb) (p+1) :=
  ((source ad).bar.boundaries p).liftQ
    ((cls (algebraicHomComplex ad hb) (p+1)).comp (algebraicCycleMap ad hb p))
    (by
      intro z hz
      exact LinearMap.mem_ker.mpr
        (Submodule.Quotient.mk_eq_zero.mpr (algebraicCycleMap_boundary ad hb z hz)))

theorem algebraicToBimodule_cls {p : ℤ} (z : (source ad).bar.cycles p) :
    algebraicToBimodule ad hb p ((source ad).bar.cls p z) =
      cls (algebraicHomComplex ad hb) (p+1)
        ((toTarget ad (markedTest z)).asCycle hb (incl_inj ad)) := rfl

#print axioms algebraicCochainLinear
#print axioms algebraicCycleMap_boundary
#print axioms algebraicToBimodule
#print axioms algebraicToBimodule_cls
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
