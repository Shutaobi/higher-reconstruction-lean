import HigherReconstruction.DiagonalShiftRowsSelectedLHActualPerturbedNormalization21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualSignedUnaryComplex21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualSignedRawDGSquare21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualBarContraction21

/-! Chain law for the actual selected perturbed projection and the square
of its literal target differential. The chain defect solves E=E δH, so
the same finite length-lowering calculation kills it. The raw and unary
squares are separately proved on these exact operators. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

theorem selectedLHActualFullBarBinaryAnticommutator21 :
    (selectedLHBarB121 S + selectedLHBinaryPerturbation21 S).comp
      (selectedLHBinaryPerturbation21 S) =
        -((selectedLHBinaryPerturbation21 S).comp (selectedLHBarB121 S)) := by
  let b := selectedLHBarB121 S
  let d := selectedLHBinaryPerturbation21 S
  have bb : b.comp b = 0 := selectedLHActualBarB1Square21 S
  have bd : (b+d).comp (b+d) = 0 := selectedLHOriginalFullBar_square21 S
  have x : (b+d).comp d + d.comp b = 0 := by
    calc
      (b+d).comp d + d.comp b = (b+d).comp (b+d) := by
        rw [LinearMap.comp_add, LinearMap.add_comp b d b, bb, zero_add, add_comm]
      _ = 0 := bd
  change (b+d).comp d = -(d.comp b)
  calc
    (b+d).comp d = ((b+d).comp d + d.comp b) - d.comp b := (add_sub_cancel_right _ _).symm
    _ = -(d.comp b) := by rw [x, zero_sub]

theorem selectedLHPerturbedProjection_chain21 :
    (selectedLHPerturbedProjection21 S C).comp
      (selectedLHBarB121 S + selectedLHBinaryPerturbation21 S) =
    (selectedLHTransferredBarD21 S C).comp (selectedLHPerturbedProjection21 S C) := by
  let W := Words k (Letter S)
  let V := Words k S.labels.Label
  let A : W →ₗ[k] V := selectedLHPerturbedProjection21 S C
  let P : W →ₗ[k] V := selectedLHTensorProjection21 S C
  let I : V →ₗ[k] W := selectedLHTensorInclusion21 S C
  let b : W →ₗ[k] W := selectedLHBarB121 S
  let d : W →ₗ[k] W := selectedLHBinaryPerturbation21 S
  let B : W →ₗ[k] W := b+d
  let H : W →ₗ[k] W := selectedLHBarHomotopy21 S C
  let K : W →ₗ[k] W := expand (selectedLHProjectorRows21 S C)
  let N : W →ₗ[k] W := selectedLHProjectPerturbationStep21 S C
  let T : V →ₗ[k] V := selectedLHTransferredBarD21 S C
  let L : W →ₗ[k] V := A.comp B
  let Q : W →ₗ[k] V := T.comp A
  have nb : N = d.comp H := rfl
  have tb : T = A.comp (d.comp I) := rfl
  have hA : A = P + A.comp N := selectedLHPerturbedProjection_fixedPoint21 S C
  have pb : P.comp b = 0 := selectedLHTensorProjection_barB1Zero21 S C
  have anti : B.comp d = -(d.comp b) := selectedLHActualFullBarBinaryAnticommutator21 S
  have hct : b.comp H + H.comp b = K - LinearMap.id := selectedLHBarContraction21 S C
  have ip : I.comp P = K := selectedLHTensorIP_sameProjector21 S C
  have r₁ : N.comp B = d.comp (H.comp B) := by rw [nb, LinearMap.comp_assoc]
  have r₂ : B.comp N = -(d.comp (b.comp H)) := by
    calc
      B.comp N = (B.comp d).comp H := by rw [nb, LinearMap.comp_assoc]
      _ = -(d.comp (b.comp H)) := by rw [anti, LinearMap.neg_comp, LinearMap.comp_assoc]
  have r : N.comp B - B.comp N = d.comp (H.comp B + b.comp H) := by
    rw [r₁, r₂, sub_neg_eq_add]
    simp only [LinearMap.comp_add]
  have hb : H.comp B + b.comp H = (K - LinearMap.id) + H.comp d := by
    change H.comp (b+d) + b.comp H = _
    rw [LinearMap.comp_add, ← hct]
    abel
  have pB : P.comp B = P.comp d := by
    change P.comp (b+d) = _
    rw [LinearMap.comp_add, pb, zero_add]
  have fL : L = P.comp d + A.comp (N.comp B) := by
    calc
      L = (P + A.comp N).comp B := congrArg (fun x => x.comp B) hA
      _ = P.comp d + A.comp (N.comp B) := by rw [LinearMap.add_comp, pB, LinearMap.comp_assoc]
  have aδ : A.comp d = P.comp d + A.comp (N.comp d) := by
    calc
      A.comp d = (P + A.comp N).comp d := congrArg (fun x => x.comp d) hA
      _ = P.comp d + A.comp (N.comp d) := by rw [LinearMap.add_comp, LinearMap.comp_assoc]
  have nd : A.comp (d.comp (H.comp d)) = A.comp (N.comp d) := by
    rw [nb, LinearMap.comp_assoc]
  have lk : L - L.comp N = T.comp P := by
    have ln : L.comp N = A.comp (B.comp N) := LinearMap.comp_assoc _ _ _
    calc
      L - L.comp N = (P.comp d + A.comp (N.comp B)) - A.comp (B.comp N) :=
        congrArg₂ (fun x y : W →ₗ[k] V => x - y) fL ln
      _ = P.comp d + A.comp (N.comp B - B.comp N) := by
        rw [LinearMap.comp_sub A (N.comp B) (B.comp N), add_sub_assoc]
      _ = P.comp d + (A.comp (d.comp K) - A.comp d + A.comp (N.comp d)) := by
        rw [r, hb, LinearMap.comp_add, LinearMap.comp_sub, LinearMap.comp_id,
          LinearMap.comp_add, LinearMap.comp_sub, nd]
      _ = A.comp (d.comp K) := by rw [aδ]; abel
      _ = T.comp P := by rw [← ip, tb, LinearMap.comp_assoc, LinearMap.comp_assoc]
  have fixL : L = T.comp P + L.comp N := by
    calc
      L = (L - L.comp N) + L.comp N := (sub_add_cancel _ _).symm
      _ = T.comp P + L.comp N := by rw [lk]
  have fixQ : Q = T.comp P + Q.comp N := by
    calc
      Q = T.comp (P + A.comp N) := congrArg (T.comp) hA
      _ = T.comp P + Q.comp N := by rw [LinearMap.comp_add, ← LinearMap.comp_assoc]
  have cancel : L-Q = (L-Q).comp N := by
    calc
      L-Q = (T.comp P + L.comp N) - (T.comp P + Q.comp N) := congrArg₂ (·-·) fixL fixQ
      _ = L.comp N - Q.comp N := by abel
      _ = (L-Q).comp N := (LinearMap.sub_comp _ _ _).symm
  exact sub_eq_zero.mp (selectedLHProjectPerturbation_eq_zero21 S C (L-Q) cancel)

theorem selectedLHTransferredBarD_square21 :
    (selectedLHTransferredBarD21 S C).comp (selectedLHTransferredBarD21 S C) = 0 := by
  let A := selectedLHPerturbedProjection21 S C
  let I := selectedLHTensorInclusion21 S C
  let T := selectedLHTransferredBarD21 S C
  let B := selectedLHBarB121 S + selectedLHBinaryPerturbation21 S
  have e : A.comp B = T.comp A := selectedLHPerturbedProjection_chain21 S C
  have ai : A.comp I = LinearMap.id := selectedLHPerturbedProjection_inclusion21 S C
  have sq : B.comp B = 0 := selectedLHOriginalFullBar_square21 S
  have h : (T.comp T).comp A = 0 := by
    rw [LinearMap.comp_assoc, ← e, ← LinearMap.comp_assoc, ← e, LinearMap.comp_assoc, sq,
      LinearMap.comp_zero]
  change T.comp T = 0
  calc
    T.comp T = (T.comp T).comp (A.comp I) := by rw [ai, LinearMap.comp_id]
    _ = ((T.comp T).comp A).comp I := (LinearMap.comp_assoc _ _ _).symm
    _ = 0 := by rw [h, LinearMap.zero_comp]

#print axioms selectedLHActualFullBarBinaryAnticommutator21
#print axioms selectedLHPerturbedProjection_chain21
#print axioms selectedLHTransferredBarD_square21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
