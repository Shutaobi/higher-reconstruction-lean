import HigherReconstruction.DiagonalBRTVCWOmegaCupSigns31
import HigherReconstruction.DiagonalBRTVCWBoundedMixedSquare

/-! The three scalar equalities in the internal differential of one
true CW cut. d on Ω^t is the published (-1)^t times the ordinary
differential. The middle B differential cancels between the two
Leibniz summands. These are only the scalars; no tensor naturality,
arity cast, or full Leibniz identity is being assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (eps eps_zero eps_succ)
open BoundedExterior (exteriorSign)
open BoundedMixedSquare (exterior_sign_succ)
open BoundedInternal (internalSign internalSign_exact)
universe u
variable (k : Type u) [Field k]

theorem cupOmegaSign_eq31 (t : ℕ) : eps k t = exteriorSign k (t : ℤ) := by
  induction t with
  | zero => rw [eps_zero]; rfl
  | succ t ih =>
    have ht : ((t+1 : ℕ) : ℤ) = (t : ℤ)+1 := Nat.cast_succ t
    rw [eps_succ,ht,exterior_sign_succ,ih]

theorem cupInternalSign_eq31 (q : ℤ) (p : ℕ) :
    internalSign k q p = exteriorSign k (q+(p : ℤ)) :=
  internalSign_exact k q p

private def cutSign31 (r s : ℤ) (m t : ℕ) : k :=
  exteriorSign k ((m : ℤ)*r + (t : ℤ)*s)

theorem cupSign_internal_target31 (r s : ℤ) (m t uₒ : ℕ) :
    eps k (t+uₒ) * cutSign31 k r s m t =
      cutSign31 k r (s+1) m t * eps k uₒ := by
  simp only [cupOmegaSign_eq31,cutSign31,← cupExteriorSign_add31]
  apply congrArg (exteriorSign k)
  simp only [Nat.cast_add]
  ring

theorem cupSign_internal_middle31 (r s : ℤ) (m t : ℕ) :
    cutSign31 k r (s+1) m t * internalSign k s m =
      exteriorSign k s * cutSign31 k (r+1) s m t * eps k t := by
  simp only [cupOmegaSign_eq31,cupInternalSign_eq31,cutSign31,← cupExteriorSign_add31]
  apply congrArg (exteriorSign k)
  ring

theorem cupSign_internal_source31 (r s : ℤ) (p m t : ℕ) :
    cutSign31 k r s m t * internalSign k (r+s) (p+m) =
      exteriorSign k s * cutSign31 k (r+1) s m t * internalSign k r p := by
  simp only [cupInternalSign_eq31,cutSign31,← cupExteriorSign_add31]
  apply congrArg (exteriorSign k)
  simp only [Nat.cast_add]
  ring

#print axioms cupOmegaSign_eq31
#print axioms cupInternalSign_eq31
#print axioms cupSign_internal_target31
#print axioms cupSign_internal_middle31
#print axioms cupSign_internal_source31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
