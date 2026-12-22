import HigherReconstruction.DiagonalBRTVNativeKoszulFoldLowering31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldParity31
import HigherReconstruction.DiagonalBRTVKoszulFoldPerturbation31

/-! The finite Neumann correction is an actual odd primitive on the
original Fold total: the correction is even and the original
contracting homotopy is odd. -/

noncomputable section
open scoped DirectSum
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem foldLowers_projector31 {r : ℕ} {f : Module.End (P k I) (foldTotalCarrier31 A)}
    (hf : foldTotalLowers31 A r f) (p q : ℤ) (he : q%2=(p-(r:ℤ))%2) :
    (foldParityProject31 A q).comp f = f.comp (foldParityProject31 A p) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldParityProject31 A q (f (foldTotalIn31 A i x)) =
    f (foldParityProject31 A p (foldTotalIn31 A i x))
  obtain ⟨z,hz⟩ := hf i x
  rw [hz,foldParityProject_on31,foldParityProject_on31]
  by_cases hi : i%2=p%2
  · have hq : (i-(r:ℤ))%2=q%2 := by omega
    rw [if_pos hq,if_pos hi,hz]
  · have hq : (i-(r:ℤ))%2≠q%2 := by omega
    rw [if_neg hq,if_neg hi,map_zero]

private theorem curvedFold_explicit31 {M : Type u} [Ring M] (D h N : M) (n : ℕ)
    (hD : (D*D)*h=h*(D*D)) (he : D*h+h*D=1+N) (hn : N^n=0) :
    D*(h*foldNeumann31 (-N) n)+(h*foldNeumann31 (-N) n)*D=1 := by
  have hN : N=D*h+h*D-1 := by rw [he]; noncomm_ring
  have hComm : D*N=N*D := by
    calc
      _ = (D*D)*h+D*h*D-D := by rw [hN]; noncomm_ring
      _ = h*(D*D)+D*h*D-D := by rw [hD]
      _ = _ := by rw [hN]; noncomm_ring
  have hNeg : D*(-N)=(-N)*D := by rw [mul_neg,neg_mul,hComm]
  have hpow : (-N)^n=0 := by rw [neg_pow,hn,mul_zero]
  let S := foldNeumann31 (-N) n
  have hs : (1-(-N))*S=1 := (foldNeumann_left31 (-N) n).trans (by rw [hpow,sub_zero])
  calc
    _ = (D*h)*S+h*(S*D) := by dsimp only [S]; noncomm_ring
    _ = (D*h)*S+h*(D*S) := by rw [foldNeumann_commutes31 hNeg n]
    _ = (D*h+h*D)*S := by noncomm_ring
    _ = 1 := by rw [he]; simpa only [sub_neg_eq_add] using hs

theorem foldAcyclicPrimitive31 (ha : DiagonalEnriched.Acyclic A.base.cochain)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i)) :
    ∃ u : Module.End (P k I) (foldTotalCarrier31 A),
      foldTotalCurved31 A * u + u * foldTotalCurved31 A = 1 ∧
      ∀ p q : ℤ, q%2=(p+1)%2 →
        (foldParityProject31 A q).comp u = u.comp (foldParityProject31 A p) := by
  let C := foldContraction_actual31 A.base ha hA
  let v := foldOrdContractionTotal31 A C
  let d := foldTotalD31 A
  let H := foldTotalH31 A
  let D := foldTotalCurved31 A
  let N := H*v+v*H
  obtain ⟨n,hn⟩ := foldCurvatureCorrection_nilpotent31 A C
  let S := foldNeumann31 (-N) n
  have he : D*v+v*D=1+N := by
    have h := foldOrdContractionTotal_law31 A C
    change d*v+v*d=1 at h
    change (d+H)*v+v*(d+H)=1+N
    calc
      _ = (d*v+v*d)+(H*v+v*H) := by noncomm_ring
      _ = _ := by rw [h]
  have hD : (D*D)*v=v*(D*D) := by
    have hc : D*D=F • (1 : Module.End (P k I) (foldTotalCarrier31 A)) := foldTotal_curvature31 A
    rw [hc,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  refine ⟨v*S,curvedFold_explicit31 D v N n hD he hn,?_⟩
  intro p q hpq
  have hnL : foldTotalLowers31 A 2 N := foldTotalLowers_add31 A
    (foldTotalLowers_mul31 A (foldTotalH_lowers31 A) (foldOrdContractionTotal_lowers31 A C))
    (foldTotalLowers_mul31 A (foldOrdContractionTotal_lowers31 A C) (foldTotalH_lowers31 A))
  have hN : foldParityProject31 A p * N = N * foldParityProject31 A p :=
    foldLowers_projector31 A hnL p p (by omega)
  have hS : foldParityProject31 A p * S = S * foldParityProject31 A p :=
    foldNeumann_commutes31 (by rw [mul_neg,neg_mul,hN]) n
  have hv : foldParityProject31 A q * v = v * foldParityProject31 A p :=
    foldLowers_projector31 A (foldOrdContractionTotal_lowers31 A C) p q (by omega)
  change foldParityProject31 A q * (v*S) = (v*S) * foldParityProject31 A p
  calc
    _ = (foldParityProject31 A q * v) * S := (mul_assoc _ _ _).symm
    _ = (v * foldParityProject31 A p) * S := by rw [hv]
    _ = v * (foldParityProject31 A p * S) := mul_assoc _ _ _
    _ = v * (S * foldParityProject31 A p) := by rw [hS]
    _ = _ := (mul_assoc _ _ _).symm

#print axioms foldLowers_projector31
#print axioms curvedFold_explicit31
#print axioms foldAcyclicPrimitive31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
