import HigherReconstruction.HTPartials
import HigherReconstruction.HTFlags

/-!
# Singularity at every prime containing the section ideal by cotangent dimension
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Local
open IsLocalRing Singular V Section Height
open MvPowerSeries (X C)
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



open ResidueDual.Node.Sing

def j₃ : Fin 3 → V := ![x,y,z]
def z₃ : Fin 3 → S K := ![𝕏,relY c,relZ c]

omit [CharZero K] in
theorem z₃_in (i : Fin 3) : z₃ c i ∈ RingHom.ker (singSection c) := by
  fin_cases i
  · exact section_x_zero c
  · exact section_y c
  · exact section_z c

theorem z₃_deriv (i k : Fin 3) : deriv (j₃ k) (z₃ c i) = if k=i then 1 else 0 := by
  have h : j₃ k ≠ t := by fin_cases k <;> decide
  obtain ⟨hy,hz⟩ := deriv_rel c (j₃ k) h
  fin_cases i
  · change deriv (j₃ k) 𝕏 = _
    rw [deriv_X]
    fin_cases k <;> rfl
  · change deriv (j₃ k) (relY c) = _
    rw [hy]
    fin_cases k <;> rfl
  · change deriv (j₃ k) (relZ c) = _
    rw [hz]
    fin_cases k <;> rfl

theorem singular_on {p : Ideal (S K)} (hp : p.IsPrime)
    (inc : RingHom.ker (singSection c) ≤ p) : ¬RegularAt (equation c) p := by
  rintro ⟨d,hflag,_,a,ha,hgen⟩
  by_cases e : p = maximalIdeal (S K)
  · subst p
    letI : Fintype V := Fintype.ofList [t,y,z,x] (by intro i; cases i <;> simp)
    have vars (i : V) : X i ∈ maximalIdeal (S K) := by
      change ¬IsUnit (X i : S K)
      rw [MvPowerSeries.isUnit_iff_constantCoeff,MvPowerSeries.constantCoeff_X]
      exact not_isUnit_zero
    have h := Conormal.bound c _ id inc X vars (fun i k => deriv_X k i) a ha hgen
    rw [show Fintype.card V = 4 by decide] at h
    exact (flag_bound c hflag).not_ge h
  · have small := lt_of_le_of_ne (le_maximalIdeal hp.ne_top) e
    have h := Conormal.bound c p j₃ inc (z₃ c) (fun i => inc (z₃_in c i)) (z₃_deriv c) a ha hgen
    rw [Fintype.card_fin] at h
    exact (short_flag c hp hflag small).not_ge h

#print axioms z₃_deriv
#print axioms singular_on

end HigherReconstruction.D5Contact.Formal.Geometry.Local

