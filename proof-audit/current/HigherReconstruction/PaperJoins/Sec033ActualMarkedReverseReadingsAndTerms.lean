import HigherReconstruction.PaperJoins.Sec033ActualPrimitiveKoszulNativePeriodCompatibleFold
import HigherReconstruction.PeifferCountReadClasses
import HigherReconstruction.HHBarSmithStrictBase
import HigherReconstruction.PaperJoins.Sec033ActualMarkedPacketScalarTransport

/-! Actual Taylor readings in both ordinary/Clifford point rows preserve
the literal fixed u action for ALL integral powers, not merely the class
on homology. This supplies the essential physical side of countable
marked-packet descent and its inverse decoding. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open BarTriangular BarVariation BarCoderivation Characteristic.Unfold
open scoped Classical
variable {k A I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

theorem decode_period33 (b : I → P k I) (d : Bool) (n p : ℤ)
    (x : Letters k (Basis k I)) :
    decode b d (n+2*p) (Characteristic.Unfold.shift (factor d*p) x) =
      flatPeriodPow33 p (decode b d n x) := by
  cases d
  · change (read k I (n+2*p) (forget (Characteristic.Unfold.shift (factor false*p) x)),0) =
      (uPow k I p • read k I n (forget x),uPow k I p • (0:ordinary k I))
    rw [relativeForget_shift33,show n+2*p=2*p+n by omega,read_shift,smul_zero]
  · change (read k I (n+2*p) (forget (Characteristic.Unfold.shift (factor true*p) x)),
      read k I (n+2*p-1) (forget (Characteristic.Unfold.shift (factor true*p) x))) =
      (uPow k I p • read k I n (forget x),uPow k I p • read k I (n-1) (forget x))
    rw [relativeForget_shift33,show n+2*p-1=2*p+(n-1) by omega,
      show n+2*p=2*p+n by omega,read_shift,read_shift]

variable {b : I → P k I} {d : Bool} {g₀ : A → ℤ}
    {m : Ops k A} (a : KoszulModel.Arrow b d g₀ m)

theorem Reverse.readings_period33 (sigma : ℤ → A → A)
    (hg : ∀ p i,g₀ (sigma p i)=g₀ i+2*p)
    (hp : ∀ (p:ℤ) (l r:List A) (i:A),
      a.f (l++sigma p i::r)=Characteristic.Unfold.shift (factor d*p) (a.f (l++i::r))) :
    MarkedActualOutRows33 sigma (Reverse.readings a) := by
  intro p l r i
  have hn : degree g₀ (l++sigma p i::r)+1 = degree g₀ (l++i::r)+1+2*p := by
    rw [BarTriangular.degree_append,BarTriangular.degree_append]
    change BarTriangular.degree g₀ l + (g₀ (sigma p i) + BarTriangular.degree g₀ r) + 1 =
      BarTriangular.degree g₀ l + (g₀ i + BarTriangular.degree g₀ r) + 1 + 2 * p
    rw [hg]
    omega
  change decode b d (degree g₀ (l++sigma p i::r)+1) (a.f (l++sigma p i::r)) =
    flatPeriodPow33 p (decode b d (degree g₀ (l++i::r)+1) (a.f (l++i::r)))
  rw [hn,hp,decode_period33]

/-- Converse on the same actual Taylor arrow recovered from a marked
coefficient row. No noncanonical choice of homogeneous row can change
the full original array because decode is injective on that degree. -/
theorem terms_period33 {F : Rows k I A} (t : Taylor b d g₀ m F)
    (sigma : ℤ → A → A) (hg : ∀ p i,g₀ (sigma p i)=g₀ i+2*p)
    (hp : MarkedActualOutRows33 sigma F) :
    ∀ (p:ℤ) (l r:List A) (i:A),
      terms t (l++sigma p i::r) =
        Characteristic.Unfold.shift (factor d*p) (terms t (l++i::r)) := by
  intro p l r i
  have hn : degree g₀ (l++sigma p i::r)+1 = degree g₀ (l++i::r)+1+2*p := by
    rw [BarTriangular.degree_append,BarTriangular.degree_append]
    change BarTriangular.degree g₀ l + (g₀ (sigma p i) + BarTriangular.degree g₀ r) + 1 =
      BarTriangular.degree g₀ l + (g₀ i + BarTriangular.degree g₀ r) + 1 + 2 * p
    rw [hg]
    omega
  have hs : Characteristic.Unfold.shift (factor d*p) (terms t (l++i::r)) ∈
      target k I d (degree g₀ (l++i::r)+1+2*p) := by
    change Characteristic.Unfold.shift (factor d*p) (terms t (l++i::r)) ∈
      Fiber k (wt d (KoszulModel.g (k:=k) (I:=I))) (degree g₀ (l++i::r)+1+2*p-1)
    apply fiber_iff.mpr
    intro z hz
    change z∈(Finsupp.mapDomain (fun v : Basis k I => (v.1,v.2+factor d*p))
      (terms t (l++i::r))).support at hz
    obtain ⟨v,hv,hzv⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
    subst z
    have hv' := fiber_iff.mp (terms_mem t (l++i::r)) v hv
    have hstep : Characteristic.Unfold.step d*factor d=2 := by cases d <;> rfl
    change KoszulModel.g (k:=k) (I:=I) v.1 + Characteristic.Unfold.step d*(v.2+factor d*p) =
      degree g₀ (l++i::r)+1+2*p-1
    change KoszulModel.g (k:=k) (I:=I) v.1 + Characteristic.Unfold.step d*v.2 =
      degree g₀ (l++i::r) at hv'
    rw [mul_add,←mul_assoc,hstep]
    omega
  have hl : terms t (l++sigma p i::r) ∈
      target k I d (BarTriangular.degree g₀ (l++sigma p i::r)+1) := encode_mem _ _
  apply decode_inj b d (BarTriangular.degree g₀ (l++sigma p i::r)+1)
    (x := terms t (l++sigma p i::r))
    (y := Characteristic.Unfold.shift (factor d*p) (terms t (l++i::r))) hl
  · rw [hn]
    exact hs
  · calc
      _ = F (l++sigma p i::r) := terms_dec t _
      _ = flatPeriodPow33 p (F (l++i::r)) := hp p l r i
      _ = _ := by
        rw [hn,decode_period33,terms_dec]

/-- Only actual strict local Koszul model data is used to get the unit
and higher zero rows for the source minimal model. -/
theorem Reverse.readings_strict33 (M : KoszulModel.Minimal b d g₀ m) (u : A)
    (hu : Characteristic.K.HExt.Unary.Monomial.Graph.WithUnit u M) : ActualOutStrict33 u (Reverse.readings M.arrow) := by
  constructor
  · have hn : degree g₀ [u]+1=0 := by
      simp [BarTriangular.degree,hu.source.degree]
    change decode b d (degree g₀ [u]+1) (M.arrow.f [u])=(1,0)
    rw [hn]
    change into b d 0 (KoszulModel.value b d 0
      (Characteristic.Unfold.forget (M.arrow.f [u]))) = (1,0)
    rw [hu.sends]
    cases d <;> rfl
  · intro w hw hn
    change decode b d (degree g₀ w+1) (M.arrow.f w)=0
    rw [hu.normalized w hw hn,map_zero]

#print axioms decode_period33
#print axioms Reverse.readings_period33
#print axioms terms_period33
#print axioms Reverse.readings_strict33
end HigherReconstruction.ContactDescent.Small.Bridge
