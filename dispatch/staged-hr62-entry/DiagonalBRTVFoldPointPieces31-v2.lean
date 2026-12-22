import HigherReconstruction.DiagonalBRTVVacuum
import HigherReconstruction.DiagonalExteriorOperators

/-! Two actual pieces of the Laurent-folded Koszul map: pure coordinate
contraction and period times wedge by the splitting vector. The
coefficient support is proved from the existing exterior basis, with
the Laurent weight used by the original Fold. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open DiagonalMixed DiagonalWeights DiagonalRect DiagonalCurved ExteriorFiniteBasis
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I : Type u} [Field k] [Fintype I]

def pointContract31 : Module.End (Target k I) (Space k I) :=
  contract (rowAll (fun i : I => AddMonoidAlgebra.single 0 (X i : P k I)))

def pointWedge31 (b : I → P k I) : Module.End (Target k I) (Space k I) :=
  wedge (fun i : I => AddMonoidAlgebra.single 1 (b i))

theorem pointContract31_wt : wt 1 (pointContract31 (k:=k) (I:=I)) := by
  have h : wt 1 (factorization
    (rowAll (fun i : I => AddMonoidAlgebra.single 0 (X i : P k I))) (0 : I → Target k I)) :=
    factorization_pi _ _ (rowAll_const (fun i : I => (X i : P k I))) (fun _ => Mono.zero _)
  simpa only [pointContract31, factorization, map_zero, add_zero] using h

theorem pointWedge31_wt (b : I → P k I) : wt 1 (pointWedge31 b) := by
  have h : wt 1 (factorization
    (0 : Module.Dual (Target k I) (I → Target k I))
    (fun i : I => AddMonoidAlgebra.single 1 (b i))) :=
    factorization_pi _ _ (fun _ _ => Mono.zero _) (fun i => Mono.single _ _ (by decide))
  simpa only [pointWedge31, factorization, map_zero, zero_add] using h

theorem pointContract31_coeff (i j : Leg I) :
    coeffs (pointContract31 (k:=k) (I:=I)) i j =
      AddMonoidAlgebra.single 0 (coeffs (contract (rowAll (fun l : I => (X l : P k I)))) i j) := by
  have he :
      changeRing I (algebraMap (P k I) (Target k I))
        (contract (rowAll (fun l : I => (X l : P k I)))) = pointContract31 :=
    change_contract (algebraMap (P k I) (Target k I)) _
  rw [← he, change_coeffs]
  rfl

theorem pointWedge31_coeff (b : I → P k I) (i j : Leg I) :
    coeffs (pointWedge31 b) i j = AddMonoidAlgebra.single 1 (coeffs (wedge b) i j) := by
  have he : pointWedge31 b =
      (AddMonoidAlgebra.single 1 (1 : P k I) : Target k I) •
        changeRing I (algebraMap (P k I) (Target k I)) (wedge b) := by
    rw [pointWedge31, change_wedge, ← map_smul]
    apply congrArg wedge
    funext l
    change (AddMonoidAlgebra.single 1 (b l) : Target k I) =
      AddMonoidAlgebra.single 1 (1 : P k I) * AddMonoidAlgebra.single 0 (b l)
    rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  rw [he, coeffs_smul, change_coeffs]
  change AddMonoidAlgebra.single 1 (1 : P k I) * AddMonoidAlgebra.single 0 (coeffs (wedge b) i j) = _
  rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]

theorem pointContract31_slot (i j : Leg I) (h : len I i + 1 ≠ len I j) :
    coeffs (pointContract31 (k:=k) (I:=I)) i j = 0 := by
  have hz := pointContract31_wt (k:=k) (I:=I) i j 0
    (show (2:ℤ)*0 ≠ 1 + len I i - len I j by omega)
  change coeffs (pointContract31 (k:=k) (I:=I)) i j 0 = 0 at hz
  rw [pointContract31_coeff, AddMonoidAlgebra.single_apply, if_pos rfl] at hz
  rw [pointContract31_coeff, hz, AddMonoidAlgebra.single_zero]

theorem pointWedge31_slot (b : I → P k I) (i j : Leg I) (h : len I i ≠ len I j+1) :
    coeffs (pointWedge31 b) i j = 0 := by
  have hz := pointWedge31_wt b i j 1
    (show (2:ℤ)*1 ≠ 1 + len I i - len I j by omega)
  change coeffs (pointWedge31 b) i j 1 = 0 at hz
  rw [pointWedge31_coeff, AddMonoidAlgebra.single_apply, if_pos rfl] at hz
  rw [pointWedge31_coeff, hz, AddMonoidAlgebra.single_zero]

variable {F : P k I} {b : I → P k I} (hb : Splits F b)

def foldPointOddPiece31 (L : Module.End (Target k I) (Space k I)) (hL : wt 1 L) :
    (point hb).obj.part (-1) →ₗ[P k I] (point hb).obj.part 0 :=
  ((L.restrictScalars (P k I)).domRestrict ((point hb).obj.part (-1))).codRestrict _ (fun x =>
    degree_on_vectors _ _ hL (-1) x.val x.property)

def foldPointEvenPiece31 (L : Module.End (Target k I) (Space k I)) (hL : wt 1 L) :
    (point hb).obj.part 0 →ₗ[P k I] (point hb).obj.part (-1) :=
  (((AddMonoidAlgebra.single (-1) (1 : P k I) : Target k I) • L).restrictScalars (P k I)
    |>.domRestrict ((point hb).obj.part 0)).codRestrict _ (by
      intro x
      let y : (point hb).obj.part 1 := ⟨L x.val, degree_on_vectors _ _ hL 0 x.val x.property⟩
      exact Fold.periodic (point hb) 1 (-1) 1 y)

theorem foldPoint_d₁_split31 :
    Fold.d₁ (point hb) =
      foldPointOddPiece31 hb pointContract31 pointContract31_wt +
      foldPointOddPiece31 hb (pointWedge31 b) (pointWedge31_wt b) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

theorem foldPoint_d₀_split31 :
    Fold.d₀ (point hb) =
      foldPointEvenPiece31 hb pointContract31 pointContract31_wt +
      foldPointEvenPiece31 hb (pointWedge31 b) (pointWedge31_wt b) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact smul_add (AddMonoidAlgebra.single (-1) (1 : P k I) : Target k I)
    (pointContract31 x.val) (pointWedge31 b x.val)

#print axioms pointContract31_wt
#print axioms pointWedge31_wt
#print axioms pointContract31_coeff
#print axioms pointWedge31_coeff
#print axioms pointContract31_slot
#print axioms pointWedge31_slot
#print axioms foldPoint_d₁_split31
#print axioms foldPoint_d₀_split31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
