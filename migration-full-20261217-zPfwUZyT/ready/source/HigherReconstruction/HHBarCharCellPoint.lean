import HigherReconstruction.HHBarCharCellYoneda

/-!
Comparison at the actual twisted endomorphism complex, not at an
abstract copy of the reduced point. The same closed matrix represents
the value at every parameter; only the quotient map changes.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

open BarTriangular BarCoderivation BarDesuspension HHBarMap
namespace MatrixBar

open Polys
namespace Family
variable [CharZero k] (M : Omission T b) (h : S ⊆ T)
  {u v : End k I} (f : _root_.Polynomial k)
set_option maxHeartbeats 650000

open HigherReconstruction.Characteristic.Envelope (Twist Cell)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)


variable (ad : Adapted T b) (t : k)

def forgetTwist : DiagonalTower.Chain (M.reduced t t) (ordinaryK b) where
  app _ := {
    toFun := fun x => ⟨x.val,x.property.1⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  comm _ x := Subtype.ext (M.untwisted t x.property).symm

theorem forget_quasi : DiagonalTower.Quasi (forgetTwist M t) := by
  constructor
  · intro n y hy
    have e : delta (D b) y.val = 0 := congrArg Subtype.val hy
    obtain ⟨z,hz,q⟩ := (zero_twist M.ad).normal 0 0 _ y.property
      (by rw [zero_df,e]; exact (good k T _).zero_mem)
    rw [zero_df] at q
    rw [add_sub_cancel_right] at hz
    let x : (M.reduced t t).X (n+1) := ⟨_,q⟩
    refine ⟨x,Subtype.ext ?_,⟨z,hz⟩,Subtype.ext ?_⟩
    · change M.df t t (y.val - delta (D b) z) = 0
      rw [M.untwisted t q,map_sub,e,D_eq,CompletedDiagonalOperators.delta_sq,sub_zero]
    · exact sub_add_cancel y.val (delta (D b) z)
  · rintro n x _ ⟨z,hz⟩
    have e : delta (D b) z.val = x.val := congrArg Subtype.val hz
    obtain ⟨u,a⟩ := reduce_primitive M.ad z.property (by rw [e]; exact x.property)
    refine ⟨u,Subtype.ext ?_⟩
    change M.df t t u.val = x.val
    rw [M.untwisted t u.property,a,e]

def atTwist (p : ℤ) :
    (source ad).bar.H p ≃ₗ[k] DiagonalClasses.H (M.full t t) (p+1) :=
  ((pointIso ad p).trans (DiagonalClasses.iso (forgetTwist M t) (forget_quasi M t) (p+1)).symm).trans
    (DiagonalClasses.iso (M.inclusion t t) (M.quasi t t) (p+1))

def reducedCycle (x : (source ad).bar.pointCycles p) :
    DiagonalClasses.cycles (M.reduced t t) (p+1) :=
  ⟨⟨realize k T x.val,prim_grade x.property.1⟩,
    Subtype.ext ((M.untwisted t (prim_grade x.property.1)).trans
      ((prim_closed ad x.property.1).mp x.property.2))⟩

def atMatrix (x : (source ad).bar.pointCycles p) :
    DiagonalClasses.cycles (M.full t t) (p+1) :=
  DiagonalClasses.onCycles (M.inclusion t t) _ (reducedCycle M ad t x)

theorem atMatrix_value (x : (source ad).bar.pointCycles p) :
    (atMatrix M ad t x).val.val = realize k T x.val := rfl

theorem atTwist_cls (z : (source ad).bar.cycles p) :
    atTwist M ad t p ((source ad).bar.chi p ((source ad).bar.cls p z)) =
      DiagonalClasses.cls (M.full t t) (p+1) (atMatrix M ad t ((source ad).bar.empty p z)) := by
  let x := reducedCycle M ad t ((source ad).bar.empty p z)
  have h : pointIso ad p ((source ad).bar.chi p ((source ad).bar.cls p z)) =
      DiagonalClasses.iso (forgetTwist M t) (forget_quasi M t) (p+1)
        (DiagonalClasses.cls (M.reduced t t) (p+1) x) := rfl
  rw [atTwist,LinearEquiv.trans_apply,LinearEquiv.trans_apply,h,LinearEquiv.symm_apply_apply]
  rfl

#print axioms atTwist
#print axioms atTwist_cls
end Family
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
