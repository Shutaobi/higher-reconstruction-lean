import HigherReconstruction.PeifferNodeFlatCoordinates
import HigherReconstruction.PeifferNodeReflection

/-! # Adding one named variable to a formal coordinate chart -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series
open MvPowerSeries
universe u v w z
variable {k : Type u} [Field k] {I : Type v} {J : Type w} [Fintype I] [Fintype J]
  {A : Type z} [CommRing A] [Algebra k A] (b : A ≃ₐ[k] MvPowerSeries I k)
  (e : Option I ≃ J)

def lift : PowerSeries A ≃+* PowerSeries (MvPowerSeries I k) :=
  RingEquiv.ofBijective (PowerSeries.map b.toRingHom)
    ⟨PowerSeries.map_injective _ b.injective,PowerSeries.map_surjective _ b.surjective⟩

def step : PowerSeries A ≃ₐ[k] MvPowerSeries J k where
  toRingEquiv := (lift b).trans (flatten (separateIndex e))
  commutes' c := by
    change flatten (separateIndex e)
      (PowerSeries.map b.toRingHom (algebraMap k (PowerSeries A) c)) = _
    rw [PowerSeries.algebraMap_apply (A:=A),PowerSeries.map_C]
    change flatten (separateIndex e) (PowerSeries.C (b (algebraMap k A c))) = _
    rw [b.commutes]
    exact flatten_coeff e c

theorem step_X : step b e PowerSeries.X = X (e none) := by
  change flatten (separateIndex e) (PowerSeries.map b.toRingHom PowerSeries.X) = _
  rw [PowerSeries.map_X,flatten_var]

theorem step_C (a : A) : step b e (PowerSeries.C a) =
    flatten (separateIndex e) (PowerSeries.C (b a)) := by
  change flatten (separateIndex e) (PowerSeries.map b.toRingHom (PowerSeries.C a)) = _
  rw [PowerSeries.map_C]
  rfl

theorem step_inner {a : A} {i : I} (ha : b a = X i) :
    step b e (PowerSeries.C a) = X (e (some i)) := by
  rw [step_C,ha,flatten_inner]

theorem step_neg {a : A} {i : I} (ha : b a = -X i) :
    step b e (PowerSeries.C a) = -X (e (some i)) := by
  rw [step_C,ha,map_neg,map_neg,flatten_inner]

def minus (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    PowerSeries A ≃ₐ[k] PowerSeries A where
  toFun := PowerSeries.rescale (-1)
  map_mul' := map_mul _
  map_add' := map_add _
  invFun := PowerSeries.rescale (-1)
  left_inv f := by
    rw [PowerSeries.rescale_rescale,neg_mul_neg,one_mul,PowerSeries.rescale_one,RingHom.id_apply]
  right_inv f := by
    rw [PowerSeries.rescale_rescale,neg_mul_neg,one_mul,PowerSeries.rescale_one,RingHom.id_apply]
  commutes' a := by
    rw [PowerSeries.algebraMap_apply (A:=A)]
    exact rescale_constant _ _

#print axioms step
#print axioms minus
end HigherReconstruction.ResidueDual.Node.Chart
