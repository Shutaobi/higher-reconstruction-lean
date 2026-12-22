import HigherReconstruction.NativeContactScalar
import HigherReconstruction.DiagonalSelectedTransportedContact

/-! Use the exact restored/changed #975 splitting and its original axes
at the native hypersurface quotient and every coefficient cutoff. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactFormal ContactFormal.Adic ContactFormal.Series
open scoped TensorProduct Classical

variable {k k₀ K : Type}
  [Field k] [Field k₀] [Field K] [Algebra k₀ K]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6500


variable (D : Split k I J)
variable (f : k₀ →+* k) (q : P k₀ I) (hq : MvPowerSeries.map f q = D.potential)
local notation "E₀" => D.restored f q hq
local notation "E₁" => change (D.restored f q hq) (algebraMap k₀ K)

theorem nativeEquation : (E₁).potential = MvPowerSeries.map (algebraMap k₀ K) q := by
  rw [changed_potential,restored_potential]

def nativeHyp : Hyp (E₁).potential ≃ₐ[K] ContactDescent.Disk.Hyp (MvPowerSeries.map (algebraMap k₀ K) q) :=
  Ideal.quotientEquivAlgOfEq (R₁:=K) (congrArg (fun p : P K I => Ideal.span {p}) (D.nativeEquation f q hq))

theorem nativeHyp_mk (x : P K I) :
    D.nativeHyp f q hq (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x :=
  Ideal.quotientEquivAlgOfEq_mk (R₁:=K) _ _

def restoredJets (x : Hyp (E₁).potential) : ContactDescent.Disk.EqCotower (K:=K) q :=
  ContactDescent.Disk.principalJets (K:=K) q (D.nativeHyp f q hq x)

theorem restoredJets_bijective : Function.Bijective (D.restoredJets (K:=K) f q hq) :=
  (ContactDescent.Disk.principalJets_bijective (K:=K) q).comp (D.nativeHyp (K:=K) f q hq).bijective

theorem restoredJets_mk (x : P k₀ I) (n : ℕ) :
    (D.restoredJets (K:=K) f q hq
      (Ideal.Quotient.mk _ (MvPowerSeries.map (algebraMap k₀ K) x))).val n =
      (1 : K) ⊗ₜ[k₀] Ideal.Quotient.mk _ (cut (k:=k₀) (coordIdeal k₀ I) n x) := by
  rw [restoredJets,nativeHyp_mk]
  exact ContactDescent.Disk.principalJets_map q x n

def shrinkNative (A : Split k I J) :
    Hyp A.potential →+* ContactDescent.Disk.Hyp A.h :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (shrinkP k (axes A.y A.w A.o)).toRingHom) (by
    intro x hx
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul]
    change Ideal.Quotient.mk (Ideal.span {A.h}) (shrinkP k (axes A.y A.w A.o) A.potential) * _ = 0
    rw [show shrinkP k (axes A.y A.w A.o) A.potential = A.h from splitF_read _ _ _ _,
      show Ideal.Quotient.mk (Ideal.span {A.h}) A.h = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),zero_mul])

theorem shrinkNative_change (x : Hyp (E₀).potential) :
    shrinkNative E₁ ((D.nativeHyp (K:=K) f q hq).symm
      (ContactDescent.Disk.hypMap (K:=K) q ((Ideal.quotientEquivAlgOfEq (R₁:=k₀)
        (congrArg (fun p : P k₀ I => Ideal.span {p}) (D.restored_potential f q hq))) x))) =
    ContactDescent.Disk.hypMap (K:=K) (E₀).h (shrinkNative E₀ x) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.quotientEquivAlgOfEq_mk]
  have H : (D.nativeHyp (K:=K) f q hq).symm
      (Ideal.Quotient.mk _ (MvPowerSeries.map (algebraMap k₀ K) a)) =
      Ideal.Quotient.mk _ (MvPowerSeries.map (algebraMap k₀ K) a) :=
    ((D.nativeHyp (K:=K) f q hq).symm_apply_eq).mpr (D.nativeHyp_mk f q hq _).symm
  rw [show ContactDescent.Disk.hypMap (K:=K) q (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (MvPowerSeries.map (algebraMap k₀ K) a) from rfl,H]
  change Ideal.Quotient.mk _ (shrinkP K (axes (E₀).y (E₀).w (E₀).o) (MvPowerSeries.map (algebraMap k₀ K) a)) =
    Ideal.Quotient.mk _ (MvPowerSeries.map (algebraMap k₀ K) (shrinkP k₀ (axes (E₀).y (E₀).w (E₀).o) a))
  rw [shrink_change]

theorem shrinkNativeJets_change (x : Hyp (E₀).potential) (n : ℕ) :
    (ContactDescent.Disk.principalJets (K:=K) (E₀).h
      (shrinkNative E₁ ((D.nativeHyp (K:=K) f q hq).symm
        (ContactDescent.Disk.hypMap (K:=K) q ((Ideal.quotientEquivAlgOfEq (R₁:=k₀)
          (congrArg (fun p : P k₀ I => Ideal.span {p}) (D.restored_potential f q hq))) x))))).val n =
    (ContactDescent.Disk.principalJets (K:=K) (E₀).h
      (ContactDescent.Disk.hypMap (K:=K) (E₀).h (shrinkNative E₀ x))).val n := by
  rw [shrinkNative_change]

#print axioms shrinkNativeJets_change
#print axioms restoredJets_bijective
#print axioms restoredJets_mk
#print axioms shrinkNative_change
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
