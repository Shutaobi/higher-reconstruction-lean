import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicFrame31

/-! The literal cubic basis rows, using the fixed SDR and exactly the
graded parenthesizations in the existing cubic equation. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 125000

def originalShortM3BasisRow31 (a d e : Sigma (J I)) : Letters k (Sigma (J I)) :=
  koszulCubicLetters31 A (p:=a.1) (q:=d.1) (r:=e.1)
    (u:=a.1+d.1-1) (v:=d.1+e.1-1) (n:=a.1+d.1+e.1-2)
    (by omega) (by omega) (by omega) (by omega)
    (Pi.single a.2 1) (Pi.single d.2 1) (Pi.single e.2 1)

def originalShortF3BasisCochain31 (a d e : Sigma (J I)) :
    (SideData.KoszulC b).X (a.1+d.1+e.1-2) :=
  koszulTransferF331 A (p:=a.1) (q:=d.1) (r:=e.1)
    (u:=a.1+d.1-1) (v:=d.1+e.1-1) (n:=a.1+d.1+e.1-2)
    (by omega) (by omega) (by omega) (by omega)
    (Pi.single a.2 1) (Pi.single d.2 1) (Pi.single e.2 1)

def originalShortF3BasisRow31 (a d e : Sigma (J I)) : Square.Flat k I :=
  into b false (a.1+d.1+e.1-2) (originalShortF3BasisCochain31 A a d e)

theorem originalShortM3Basis_read31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (i : J I p) (j : J I q) (l : J I r) :
    originalShortM3BasisRow31 A ⟨p,i⟩ ⟨q,j⟩ ⟨r,l⟩ =
      koszulCubicLetters31 A eu ev el er (Pi.single i 1) (Pi.single j 1) (Pi.single l 1) := by
  have h₁ : u=p+q-1 := by omega
  have h₂ : v=q+r-1 := by omega
  have h₃ : n=p+q+r-2 := by omega
  subst u
  subst v
  subst n
  rfl

theorem originalShortF3Basis_read31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (i : J I p) (j : J I q) (l : J I r) :
    originalShortF3BasisRow31 A ⟨p,i⟩ ⟨q,j⟩ ⟨r,l⟩ =
      into b false n (koszulTransferF331 A eu ev el er (Pi.single i 1) (Pi.single j 1) (Pi.single l 1)) := by
  have h₁ : u=p+q-1 := by omega
  have h₂ : v=q+r-1 := by omega
  have h₃ : n=p+q+r-2 := by omega
  subst u
  subst v
  subst n
  rfl

theorem originalShortM3Basis_grade31 (a d e c : Sigma (J I))
    (h : c ∈ (originalShortM3BasisRow31 A a d e).support) :
    susp (J I) c = degree (susp (J I)) [a,d,e] + 1 := by
  rcases a with ⟨p,i⟩
  rcases d with ⟨q,j⟩
  rcases e with ⟨r,l⟩
  let eu : p+q=(p+q-1)+1 := by omega
  let ev : q+r=(q+r-1)+1 := by omega
  let el : ((p+q-1)+1)+r=((p+q+r-2)+1)+1 := by omega
  let er : p+((q+r-1)+1)=((p+q+r-2)+1)+1 := by omega
  rw [originalShortM3Basis_read31 A eu ev el er i j l] at h
  exact koszulCubicLetters_grade31 A eu ev el er i j l c h

#print axioms originalShortM3Basis_read31
#print axioms originalShortF3Basis_read31
#print axioms originalShortM3Basis_grade31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
