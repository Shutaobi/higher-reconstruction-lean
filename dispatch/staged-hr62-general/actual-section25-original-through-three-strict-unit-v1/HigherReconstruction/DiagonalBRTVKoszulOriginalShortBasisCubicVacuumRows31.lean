import HigherReconstruction.DiagonalBRTVKoszulOriginalShortCubicBasisRows31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicLeftVacuum31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicMiddleVacuum31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicRightVacuum31

/-! The three original raw vacuum identities read exactly on the
actual cubic basis rows used in the literal short operator. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "vac" => (Sigma.mk (0 : ℤ) (vacuumColumn I) : Sigma (J I))

private theorem originalShortCubicBasisRows_zeroFrame31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (i : J I p) (j : J I q) (z : J I r)
    (hF : koszulTransferF331 A eu ev el er (Pi.single i 1) (Pi.single j 1) (Pi.single z 1) = 0)
    (hm : koszulTransferM331 A eu ev el er (Pi.single i 1) (Pi.single j 1) (Pi.single z 1) = 0) :
    originalShortF3BasisCochain31 A (Sigma.mk p i) (Sigma.mk q j) (Sigma.mk r z) = 0 ∧
      originalShortM3BasisRow31 A (Sigma.mk p i) (Sigma.mk q j) (Sigma.mk r z) = 0 := by
  constructor
  · have hu : u=p+q-1 := by omega
    have hv : v=q+r-1 := by omega
    have hn : n=p+q+r-2 := by omega
    subst u
    subst v
    subst n
    exact hF
  · rw [originalShortM3Basis_read31 A eu ev el er i j z,koszulCubicLetters31,hm]
    simp only [koszulCoordinateLetters31,Pi.zero_apply,Finsupp.single_zero,Finset.sum_const_zero]

private theorem originalShortCubicBasisRows_leftVacuum31 (x z : Sigma (J I)) :
    originalShortF3BasisCochain31 A vac x z = 0 ∧ originalShortM3BasisRow31 A vac x z = 0 := by
  rcases x with ⟨q,j⟩
  rcases z with ⟨r,l⟩
  obtain ⟨u,rfl⟩ : ∃ u : ℤ, q=u+1 := ⟨q-1,by omega⟩
  let n : ℤ := (u+1)+r-2
  have e : (u+1)+r=(n+1)+1 := by dsimp [n]; omega
  obtain ⟨hF,hm⟩ := originalTransferCubic_leftUnit31 A e (Pi.single j 1) (Pi.single l 1)
  exact originalShortCubicBasisRows_zeroFrame31 A (zero_add (u+1)) e e (zero_add ((n+1)+1))
    (vacuumColumn I) j l hF hm

private theorem originalShortCubicBasisRows_middleVacuum31 (x z : Sigma (J I)) :
    originalShortF3BasisCochain31 A x vac z = 0 ∧ originalShortM3BasisRow31 A x vac z = 0 := by
  rcases x with ⟨p,i⟩
  rcases z with ⟨r,l⟩
  obtain ⟨u,rfl⟩ : ∃ u : ℤ, p=u+1 := ⟨p-1,by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v : ℤ, r=v+1 := ⟨r-1,by omega⟩
  let n : ℤ := (u+1)+(v+1)-2
  have e : (u+1)+(v+1)=(n+1)+1 := by dsimp [n]; omega
  obtain ⟨hF,hm⟩ := originalTransferCubic_middleUnit31 A e (Pi.single i 1) (Pi.single l 1)
  exact originalShortCubicBasisRows_zeroFrame31 A (add_zero (u+1)) (zero_add (v+1)) e e
    i (vacuumColumn I) l hF hm

private theorem originalShortCubicBasisRows_rightVacuum31 (x z : Sigma (J I)) :
    originalShortF3BasisCochain31 A x z vac = 0 ∧ originalShortM3BasisRow31 A x z vac = 0 := by
  rcases x with ⟨p,i⟩
  rcases z with ⟨q,j⟩
  obtain ⟨v,rfl⟩ : ∃ v : ℤ, q=v+1 := ⟨q-1,by omega⟩
  let n : ℤ := p+(v+1)-2
  have e : p+(v+1)=(n+1)+1 := by dsimp [n]; omega
  obtain ⟨hF,hm⟩ := originalTransferCubic_rightUnit31 A e (Pi.single i 1) (Pi.single j 1)
  exact originalShortCubicBasisRows_zeroFrame31 A e (add_zero (v+1)) (add_zero ((n+1)+1)) e
    i j (vacuumColumn I) hF hm

theorem originalShortCubicBasisRows_vacuum31 (x y z : Sigma (J I)) (h : vac ∈ [x,y,z]) :
    originalShortF3BasisCochain31 A x y z = 0 ∧ originalShortM3BasisRow31 A x y z = 0 := by
  rcases List.mem_cons.mp h with hx | htail
  · subst x
    exact originalShortCubicBasisRows_leftVacuum31 A y z
  · rcases List.mem_cons.mp htail with hy | hz
    · subst y
      exact originalShortCubicBasisRows_middleVacuum31 A x z
    · have e : vac = z := by simpa using hz
      subst z
      exact originalShortCubicBasisRows_rightVacuum31 A x y

#print axioms originalShortCubicBasisRows_vacuum31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
