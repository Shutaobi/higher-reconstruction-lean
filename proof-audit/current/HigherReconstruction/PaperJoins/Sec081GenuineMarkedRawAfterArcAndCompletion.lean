import HigherReconstruction.PaperJoins.Sec081OriginalStrictRawFromKarArrowsAndBCLNegative
import HigherReconstruction.D5GeoCompletedChartMarkedTerm

/-! The two actual scalar extensions of the raw algebra; no universal claim on the completed algebra. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.BarRead
open Moment.Transfer Moment.Transfer.Extending
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic BarCoderivation
open PeifferBar PeifferBar.Adjoined
open scoped TensorProduct
universe u v
set_option autoImplicit false
set_option maxHeartbeats 650000

/-- The original base scalar, before/after the tensor inclusion. No flatness. -/
private theorem cartanCoefficientBalances81 {B O L : Type u}
    [CommRing B] [CommRing O] [Ring L] [Algebra B O] [Algebra B L] (b : B) :
    (1 : O) ⊗ₜ[B] (algebraMap B L b) = (algebraMap B O b) ⊗ₜ[B] (1 : L) := by
  calc
    _ = (1 : O) ⊗ₜ[B] (b • (1 : L)) := by rw [Algebra.smul_def, mul_one]
    _ = _ := by rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

private theorem allTensorRawFromTwoFactors81 {B O L : Type u}
    [CommRing B] [CommRing O] [Ring L] [Algebra B O] [Algebra B L]
    {A : Type v} [Ring A] (F G : O ⊗[B] L →+* A)
    (scalar : ∀ o : O, F (o ⊗ₜ[B] (1 : L)) = G (o ⊗ₜ[B] (1 : L)))
    (right : ∀ l : L, F ((1 : O) ⊗ₜ[B] l) = G ((1 : O) ⊗ₜ[B] l)) : F = G := by
  apply DFunLike.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero F).trans (map_zero G).symm
  | tmul o l =>
    have h : o ⊗ₜ[B] l = (o ⊗ₜ[B] (1 : L)) * ((1 : O) ⊗ₜ[B] l) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h, map_mul, map_mul, scalar, right]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The actual shape of the project comparison is Z⊗_D(O⊗_BΛ), not a
polynomial path algebra over the completed base. The two ring maps may still
take values in a ring with no chosen central B, O, D or Z action. -/
theorem originalMarkedRawAfterArcAndCompletion81
    {B O D Z L : Type u} [CommRing B] [CommRing O] [CommRing D] [CommRing Z] [Ring L]
    [Algebra B O] [Algebra B L] [Algebra O D] [Algebra D Z]
    [Algebra D (O ⊗[B] L)] [IsScalarTower O D (O ⊗[B] L)]
    {b : Weyl.Vec B} (P : Extended b L) (univ : Universal P)
    {A : Type v} [Ring A] (F G : Z ⊗[D] (O ⊗[B] L) →+* A)
    (scalar : ∀ z : Z, F (z ⊗ₜ[D] (1 : O ⊗[B] L)) = G (z ⊗ₜ[D] (1 : O ⊗[B] L)))
    (vertices : ∀ j, F ((1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] P.E j)) =
                          G ((1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] P.E j)))
    (arrows : ∀ a, F ((1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] P.X a)) =
                        G ((1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] P.X a)))
    (out : F ((1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] P.U)) = G ((1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] P.U)))
    (back : F ((1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] P.Z)) = G ((1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] P.Z))) :
    F = G := by
  let j : L →+* (O ⊗[B] L) := Algebra.TensorProduct.includeRight.toRingHom
  let q : O ⊗[B] L →+* (Z ⊗[D] (O ⊗[B] L)) := Algebra.TensorProduct.includeRight.toRingHom
  have disk (o : O) : F (q (o ⊗ₜ[B] (1 : L))) = G (q (o ⊗ₜ[B] (1 : L))) := by
    have h : q (o ⊗ₜ[B] (1 : L)) =
        (algebraMap D Z (algebraMap O D o)) ⊗ₜ[D] (1 : O ⊗[B] L) := by
      change (1 : Z) ⊗ₜ[D] (algebraMap O (O ⊗[B] L) o) = _
      rw [IsScalarTower.algebraMap_apply O D (O ⊗[B] L)]
      exact cartanCoefficientBalances81 (algebraMap O D o)
    rw [h]
    exact scalar _
  have cartan (r : B) : F (q (j (algebraMap B L r))) = G (q (j (algebraMap B L r))) := by
    have h : j (algebraMap B L r) = (algebraMap B O r) ⊗ₜ[B] (1 : L) :=
      cartanCoefficientBalances81 r
    rw [h]
    exact disk _
  have hold := originalRawRingMapsAgreeOnMarkedCartan81 P univ
    ((F.comp q).comp j) ((G.comp q).comp j) cartan vertices arrows out back
  have hon : F.comp q = G.comp q := allTensorRawFromTwoFactors81 (F.comp q) (G.comp q)
    disk (fun x => DFunLike.congr_fun hold x)
  exact allTensorRawFromTwoFactors81 F G scalar (fun x => DFunLike.congr_fun hon x)

#print axioms originalMarkedRawAfterArcAndCompletion81
end HigherReconstruction.D5Contact.Formal.Geometry.BarRead
end
