import HigherReconstruction.HRMarkedCFAffineDomain31
import Mathlib.GroupTheory.Perm.Sign

/-! Relabelling the literal ambient aerial vertices moves the real
and imaginary slots together and keeps the ordered ground slots.
Its exact ambient first-jet determinant is +1. This is the aerial
relabel of AMM I.1, not a graph-edge ordering convention. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {b m : ℕ}
set_option maxHeartbeats 850000

abbrev CFAmbientOrientedSlot31 (b m : ℕ) := (Fin (b+1) × Bool) ⊕ Fin m

def cfCFAmbientAerialPerm31 (σ : Equiv.Perm (Fin (b+1))) :
    Equiv.Perm (CFAmbientOrientedSlot31 b m) :=
  Equiv.sumCongr (Equiv.prodCongrLeft (fun _ : Bool => σ)) (Equiv.refl (Fin m))

theorem cfCFAmbientAerialPerm_sign31 (σ : Equiv.Perm (Fin (b+1))) :
    Equiv.Perm.sign (cfCFAmbientAerialPerm31 (m:=m) σ) = 1 := by
  rw [cfCFAmbientAerialPerm31,Equiv.Perm.sign_sumCongr,Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_refl,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_bool]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> rw [e] <;> decide

variable {K : Type z} [Field K]

def cfCFAmbientAerialRelabelJet31 (σ : Equiv.Perm (Fin (b+1))) :
    Matrix (CFAmbientOrientedSlot31 b m) (CFAmbientOrientedSlot31 b m) K :=
  (1 : Matrix (CFAmbientOrientedSlot31 b m) (CFAmbientOrientedSlot31 b m) K).submatrix
    (cfCFAmbientAerialPerm31 σ) id

theorem cfCFAmbientAerialRelabelJet_det31 (σ : Equiv.Perm (Fin (b+1))) :
    (cfCFAmbientAerialRelabelJet31 (K:=K) (m:=m) σ).det = 1 := by
  simp only [cfCFAmbientAerialRelabelJet31,Matrix.det_permute,Matrix.det_one,
    cfCFAmbientAerialPerm_sign31,Units.val_one,Int.cast_one,mul_one]

variable [LinearOrder K]

def cfCFAerialRelabel31 (σ : Equiv.Perm (Fin (b+1))) (U : CFConfPlus31 K b m) :
    CFConfPlus31 K b m where
  air i := U.air (σ i)
  real := U.real
  positive i := U.positive (σ i)
  distinct := U.distinct.comp σ.injective
  ordered := U.ordered

def cfCFAmbientCoordinates31 (U : CFConfPlus31 K b m) : CFAmbientOrientedSlot31 b m → K
  | .inl (i,false) => (U.air i).1
  | .inl (i,true) => (U.air i).2
  | .inr j => U.real j

theorem cfCFAmbientAerialRelabel_coordinates31
    (σ : Equiv.Perm (Fin (b+1))) (U : CFConfPlus31 K b m) :
    cfCFAmbientCoordinates31 (cfCFAerialRelabel31 σ U) =
      cfCFAmbientCoordinates31 U ∘ cfCFAmbientAerialPerm31 σ := by
  funext j
  rcases j with ⟨i,c⟩ | j
  · cases c <;> rfl
  · rfl

#print axioms cfCFAmbientAerialPerm_sign31
#print axioms cfCFAmbientAerialRelabelJet_det31
#print axioms cfCFAmbientAerialRelabel_coordinates31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
