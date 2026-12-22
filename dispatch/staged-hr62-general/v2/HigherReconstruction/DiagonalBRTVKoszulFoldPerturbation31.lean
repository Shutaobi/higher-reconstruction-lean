import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Algebra.Operations

/-! Finite correction of the same bounded P-module contracting homotopy
when the degree -1 Koszul action is folded into its curved differential.
The nilpotent input is the degree-lowering composite, not an inverse. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u
set_option maxHeartbeats 850000

section Ring
variable {A : Type u} [Ring A]

def foldNeumann31 (N : A) : ℕ → A
  | 0 => 0
  | n+1 => 1 + N * foldNeumann31 N n

theorem foldNeumann_left31 (N : A) (n : ℕ) :
    (1-N)*foldNeumann31 N n = 1-N^n := by
  induction n with
  | zero => rw [foldNeumann31,mul_zero,pow_zero,sub_self]
  | succ n ih =>
    rw [foldNeumann31]
    calc
      _ = (1-N)+N*((1-N)*foldNeumann31 N n) := by noncomm_ring
      _ = _ := by rw [ih,pow_succ']; noncomm_ring

theorem foldNeumann_commutes31 {D N : A} (hc : D*N=N*D) (n : ℕ) :
    D * foldNeumann31 N n = foldNeumann31 N n * D := by
  induction n with
  | zero => rw [foldNeumann31,mul_zero,zero_mul]
  | succ n ih =>
    rw [foldNeumann31]
    calc
      _ = D + (D*N)*foldNeumann31 N n := by noncomm_ring
      _ = D + N*(D*foldNeumann31 N n) := by rw [hc,mul_assoc]
      _ = D + (N*foldNeumann31 N n)*D := by rw [ih,mul_assoc]
      _ = _ := by noncomm_ring

theorem curvedFold_contraction_of_nilpotent31 (D h : A)
    (hc : (D*D)*h = h*(D*D)) (hn : ∃ n : ℕ, (D*h+h*D-1)^n=0) :
    ∃ h' : A, D*h'+h'*D=1 := by
  let N := D*h+h*D-1
  have hn' : ∃ n : ℕ, N^n=0 := hn
  have hDN : D*N=N*D := by
    calc
      _ = (D*D)*h+D*h*D-D := by dsimp only [N]; noncomm_ring
      _ = h*(D*D)+D*h*D-D := by rw [hc]
      _ = _ := by dsimp only [N]; noncomm_ring
  have hDNeg : D*(-N)=(-N)*D := by rw [mul_neg,neg_mul,hDN]
  obtain ⟨n,hn⟩ := hn'
  have hneg : (-N)^n=0 := by rw [neg_pow,hn,mul_zero]
  let S := foldNeumann31 (-N) n
  have hs : (1-(-N))*S=1 := (foldNeumann_left31 (-N) n).trans (by rw [hneg,sub_zero])
  have hshape : D*h+h*D=1-(-N) := by dsimp only [N]; noncomm_ring
  refine ⟨h*S,?_⟩
  calc
    _ = (D*h)*S + h*(S*D) := by noncomm_ring
    _ = (D*h)*S + h*(D*S) := by rw [foldNeumann_commutes31 hDNeg n]
    _ = (D*h+h*D)*S := by noncomm_ring
    _ = 1 := by rw [hshape,hs]

end Ring

theorem koszulFold_contract_of_nilpotent31 {P V : Type u} [CommRing P]
    [AddCommGroup V] [Module P V] (F : P) (d H h : Module.End P V)
    (hold : d*h+h*d=1)
    (hcurv : (d+H)*(d+H)=F • 1)
    (hn : ∃ n : ℕ, (H*h+h*H)^n=0) :
    ∃ h' : Module.End P V, (d+H)*h'+h'*(d+H)=1 := by
  have hcentral : ((d+H)*(d+H))*h = h*((d+H)*(d+H)) := by
    rw [hcurv,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  apply curvedFold_contraction_of_nilpotent31 (d+H) h hcentral
  have hc : (d+H)*h+h*(d+H)-1 = H*h+h*H := by
    calc
      _ = (d*h+h*d-1)+(H*h+h*H) := by noncomm_ring
      _ = _ := by rw [hold,sub_self,zero_add]
  rw [hc]
  exact hn

#print axioms foldNeumann_left31
#print axioms foldNeumann_commutes31
#print axioms curvedFold_contraction_of_nilpotent31
#print axioms koszulFold_contract_of_nilpotent31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
