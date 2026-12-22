import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31

/-! The literal binary basis rows of the original native Koszul SDR.
Both are chosen in the forced integer degrees; the reads along any
proof of the same degree equation are part of the interface. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

def originalShortM2BasisRow31 (a d : Sigma (J I)) : Letters k (Sigma (J I)) :=
  koszulProjectedLetters31 A (p:=a.1) (q:=d.1) (n:=((a.1+d.1)-1)+1)
    (by omega) (Pi.single a.2 1) (Pi.single d.2 1)

def originalShortF2BasisCochain31 (a d : Sigma (J I)) :
    (SideData.KoszulC b).X (a.1+d.1-1) :=
  koszulTransferF231 A (p:=a.1) (q:=d.1) (n:=a.1+d.1-1)
    (by omega) (Pi.single a.2 1) (Pi.single d.2 1)

def originalShortF2BasisRow31 (a d : Sigma (J I)) : Square.Flat k I :=
  into b false (a.1+d.1-1) (originalShortF2BasisCochain31 A a d)

theorem originalShortM2Basis_read31 {p q n : ℤ} (e : p+q=n+1)
    (i : J I p) (j : J I q) :
    originalShortM2BasisRow31 A ⟨p,i⟩ ⟨q,j⟩ =
      koszulProjectedLetters31 A e (Pi.single i 1) (Pi.single j 1) := by
  have en : n=p+q-1 := by omega
  subst n
  rfl

theorem originalShortF2Basis_read31 {p q n : ℤ} (e : p+q=n+1)
    (i : J I p) (j : J I q) :
    originalShortF2BasisRow31 A ⟨p,i⟩ ⟨q,j⟩ =
      into b false n (koszulTransferF231 A e (Pi.single i 1) (Pi.single j 1)) := by
  have en : n=p+q-1 := by omega
  subst n
  rfl

theorem originalShortM2Basis_grade31 (a d c : Sigma (J I))
    (h : c ∈ (originalShortM2BasisRow31 A a d).support) :
    susp (J I) c = degree (susp (J I)) [a,d] + 1 := by
  rcases a with ⟨p,i⟩
  rcases d with ⟨q,j⟩
  let e : p+q=(p+q-1)+1 := by omega
  rw [originalShortM2Basis_read31 A e i j,koszulProjectedLetters_coordinate31 A e] at h
  have hc := koszulCoordinateLetters_support31 _ _ c h
  simp only [susp,degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

#print axioms originalShortM2Basis_read31
#print axioms originalShortF2Basis_read31
#print axioms originalShortM2Basis_grade31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
