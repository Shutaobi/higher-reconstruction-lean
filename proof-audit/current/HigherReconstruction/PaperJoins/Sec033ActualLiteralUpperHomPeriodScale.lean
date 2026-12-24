import HigherReconstruction.PaperJoins.Sec033ActualLiteralUpperEndkCanonicalPeriod

/-! Genuine Laurent-linear graded Hom shift, including two different
original framed probes. The off-diagonal Hom of the actual triangular
comparison is shifted along with the two End rows. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Upper
open HigherReconstruction.DiagonalRight HigherReconstruction.DiagonalTower
open HigherReconstruction.DiagonalCurved HigherReconstruction.DiagonalWeights
open HigherReconstruction.DiagonalDGA HigherReconstruction.DiagonalTensor
open HigherReconstruction.FormalDiagonalHessian
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} (U V : Probe A p)
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

private theorem actualHomLaurentScalar_grade33 {n a : ℤ} {x : V.space} {c : Periodic A}
    (hc : Mono a c) (hx : x∈V.obj.part n) : c • x∈V.obj.part (a+n) := by
  rw [V.frame.grade] at hx ⊢
  intro j
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
  have h := hc.mul (hx j)
  simpa only [add_assoc] using h

def literalHomScale33 (s : ℤ) {n m : ℤ} (e : n+2*s=m) : Ar U V n →ₗ[A] Ar U V m where
  toFun x := ⟨literalLaurentPower33 A s • x.val,by
    intro t z hz
    change literalLaurentPower33 A s • x.val z∈V.obj.part (t+m)
    have h := actualHomLaurentScalar_grade33 V
      (Mono.single (1:A) s (rfl : 2*s=2*s)) (x.property t z hz)
    rwa [show 2*s+(t+n)=t+m by omega] at h⟩
  map_add' x y := by
    apply Subtype.ext
    change literalLaurentPower33 A s • (x.val+y.val)=
      literalLaurentPower33 A s • x.val+literalLaurentPower33 A s • y.val
    exact smul_add _ _ _
  map_smul' c x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    change literalLaurentPower33 A s • (c • x.val z)=c • (literalLaurentPower33 A s • x.val z)
    rw [←IsScalarTower.algebraMap_smul (Periodic A) c,
      ←IsScalarTower.algebraMap_smul (Periodic A) c]
    exact smul_comm _ _ _

theorem literalHomScale_apply33 (s : ℤ) {n m : ℤ} (e : n+2*s=m)
    (x : Ar U V n) (z : U.space) :
    (literalHomScale33 U V s e x).val z=literalLaurentPower33 A s • x.val z := rfl

theorem literalHomScale_inverse33 (s : ℤ) {n m : ℤ} (e : n+2*s=m)
    (e' : m+2*(-s)=n) (x : Ar U V n) :
    literalHomScale33 U V (-s) e' (literalHomScale33 U V s e x)=x := by
  apply Subtype.ext
  change literalLaurentPower33 A (-s) • (literalLaurentPower33 A s • x.val)=x.val
  rw [smul_smul]
  have h : literalLaurentPower33 A (-s)*literalLaurentPower33 A s=1 := by
    rw [literalLaurentPower33,literalLaurentPower33,AddMonoidAlgebra.single_mul_single,
      neg_add_cancel,one_mul]
    rfl
  rw [h,one_smul]

#print axioms literalHomScale33
#print axioms literalHomScale_apply33
#print axioms literalHomScale_inverse33
end HigherReconstruction.Characteristic.Upper
