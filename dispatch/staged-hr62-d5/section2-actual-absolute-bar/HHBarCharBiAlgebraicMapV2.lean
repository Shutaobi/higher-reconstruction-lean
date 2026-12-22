import HigherReconstruction.HHBarCharBiAlgebraicApp
import HigherReconstruction.DiagonalBiactionTarget

/-! The all-cochain map into the original restricted absolute bimodule
Hom. Its differential carries the suspension sign; on cycles it is the
previously used characteristic comparison, literally. -/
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
open DiagonalBar (markedTest)

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {b : I → P k I} {T : Finset I} (ad : Adapted T b)
  {F : P k I} (hb : Splits F b)
  {p q t : ℤ}

abbrev algebraicBarSource := (frame ad).bi.asModule (incl ad) (incl_inj ad)

abbrev algebraicBarTarget :=
  (envelopeInclusion (incl ad) (incl_inj ad)).res (diagonalModule hb)

def algebraicFamily {z : Op k (Index k T)} (hz : HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z) :
    Family (algebraicBarSource ad) (algebraicBarTarget ad hb) (p+1) :=
  fun _ q t e => {
    toFun := algebraicApp ad hz e.down
    map_add' x y := map_add (algebraicApp ad hz e.down) x y
    map_smul' r x := by
      change algebraicApp ad hz e.down (r • (show (DiagonalBar.bar (source ad)).X q from x)) =
        baseSpec (constantMap k I r) • (show rows k I t from algebraicApp ad hz e.down x)
      rw [baseSpec_k,map_smul]
      rfl }

theorem algebraicFamily_respects_pure {z : Op k (Index k T)} (hz : HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z) {r s l : ℤ}
    (a : q+r=s) (d : (p+1)+q=t) (c : (p+1)+s=l) (e : t+r=l)
    (i : Place r) (x : (algebra ad).c.X i.p) (y : (algebra ad).c.X i.q)
    (v : (DiagonalBar.bar (source ad)).X q) :
    algebraicApp ad hz c ((frame ad).bi.operation a (pure (algebra ad).c (algebra ad).c i x y) v) =
      (algebraicBarTarget ad hb).act (X := ()) (Y := ()) t r l e
        (pure (algebra ad).c (algebra ad).c i x y) (algebraicApp ad hz d v) := by
  rw [operation_pure,target_action,twist_map,
    algebraicApp_left ad hz _ (show (p+1)+(q+i.p)=t+i.p by omega) _,
    algebraicApp_right ad hz _ d _,← twist_sum]
  rw [show i.q*(q+i.p)+(p+1)*i.q=i.q*(t+i.p) by rw [← d]; ring]

theorem algebraicFamily_respects {z : Op k (Index k T)} (hz : HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z) :
    Respects (algebraicFamily ad hb hz) := by
  intro X Y q r s t l a d c e w v
  change algebraicApp ad hz c ((frame ad).bi.operation a w v) =
    (algebraicBarTarget ad hb).act (X := ()) (Y := ()) t r l e w (algebraicApp ad hz d v)
  induction w using induction_space (algebra ad).c (algebra ad).c with
  | zero => simp
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | basic i x y => exact algebraicFamily_respects_pure ad hb hz a d c e i x y v

def algebraicMap {z : Op k (Index k T)} (hz : HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z) :
    (maps (algebraicBarSource ad) (algebraicBarTarget ad hb)).X (p+1) :=
  ⟨algebraicFamily ad hb hz,algebraicFamily_respects ad hb hz⟩

theorem algebraicMap_cycle (z : (source ad).bar.cycles p) :
    algebraicMap ad hb (show HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z.val from z.property.1) =
      (toTarget ad (markedTest z)).asMap hb (incl_inj ad) := by
  apply graded_ext
  intro X q t e v
  cases X
  exact algebraicApp_cycle ad z e v

theorem algebraicMap_d {z : Op k (Index k T)} (hz : HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z) :
    (maps (algebraicBarSource ad) (algebraicBarTarget ad hb)).d (p+1) (algebraicMap ad hb hz) =
      -algebraicMap ad hb ((source ad).bar.diff_form hz) := by
  apply graded_ext
  intro X q s e v
  obtain ⟨rfl⟩ : (p+1)+q+1=s := by omega
  cases X
  rw [maps_d _ _ (rfl : (p+1)+q=(p+1)+q)]
  change (ordinaryK b).d _ (algebraicApp ad hz rfl v) -
      twist (p+1) (algebraicApp ad hz (by omega : (p+1)+(q+1)=(p+1)+q+1)
        ((DiagonalBar.bar (source ad)).d q v)) =
      -algebraicApp ad ((source ad).bar.diff_form hz) (by omega : (p+1)+1+q=(p+1)+q+1) v
  rw [algebraicApp_d]
  abel

#print axioms algebraicFamily_respects_pure
#print axioms algebraicFamily_respects
#print axioms algebraicMap_cycle
#print axioms algebraicMap_d
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
