import HigherReconstruction.DiagonalSelectedTwRescalePart
import HigherReconstruction.DiagonalBRTVEntryCok
/-!
# Transport the actual cokernel of d₁ as a module over the common R
The map of ambient disks lifts exactly the presentation comparison;
this is used before linearity over R can be asserted.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
open MvPowerSeries FormalDiagonalHessian BRTV DiagonalWeights
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Z2
open scoped Classical
variable {k R I J : Type} [Field k] [CommRing R] [Algebra k R]
    {F : P k I} {G : P k J} {s : Fibre k R F} {t : Fibre k R G}
    (a : Lift s t)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 8000
variable (Q : Factor (P k I) F)

def onCok : Q.cok →ₛₗ[a.α.toRingEquiv.toRingHom] (a.factor Q).cok :=
  (LinearMap.range Q.d₁).mapQ (LinearMap.range (a.factor Q).d₁)
    (a.onPart Q.size 0) (fun x hx => (a.actual_range Q x).mpr hx)

theorem onCok_mk (x : Q.size.part (P k I) 0) :
    a.onCok Q ((LinearMap.range Q.d₁).mkQ x) =
      (LinearMap.range (a.factor Q).d₁).mkQ (a.onPart Q.size 0 x) := rfl

theorem onCok_bij : Function.Bijective (a.onCok Q) := by
  constructor
  · intro x y e
    apply sub_eq_zero.mp
    have z : a.onCok Q (x - y) = 0 := by rw [map_sub,e,sub_self]
    revert z
    generalize x - y = u
    obtain ⟨v,rfl⟩ := (LinearMap.range Q.d₁).mkQ_surjective u
    rw [a.onCok_mk]
    exact fun h => (Submodule.Quotient.mk_eq_zero _).mpr
      ((a.actual_range Q v).mp ((Submodule.Quotient.mk_eq_zero _).mp h))
  · intro x
    obtain ⟨y,rfl⟩ := (LinearMap.range (a.factor Q).d₁).mkQ_surjective x
    refine ⟨(LinearMap.range Q.d₁).mkQ (a.back.onPart Q.size 0 y),?_⟩
    rw [a.onCok_mk,a.onPart_onto]

def same_base : (s.entryCok Q).M →ₗ[R] (t.entryCok (a.factor Q)).M where
  toFun := a.onCok Q
  map_add' := map_add (a.onCok Q)
  map_smul' r x := by
    obtain ⟨u,rfl⟩ := s.onto r
    change a.onCok Q (s.act (U:=Q.cok) (s.π u) x) =
      t.act (U:=(a.factor Q).cok) (s.π u) (a.onCok Q x)
    rw [s.act_eq Q.killed,← a.commute,t.act_eq (a.factor Q).killed]
    exact (a.onCok Q).map_smulₛₗ u x

def entryIso : (s.entryCok Q).M ≃ₗ[R] (t.entryCok (a.factor Q)).M :=
  LinearEquiv.ofBijective (a.same_base Q) (a.onCok_bij Q)

#print axioms onCok
#print axioms onCok_bij
#print axioms same_base
#print axioms entryIso
end HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
end
