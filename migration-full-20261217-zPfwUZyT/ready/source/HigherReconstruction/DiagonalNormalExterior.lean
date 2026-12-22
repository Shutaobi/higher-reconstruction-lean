import HigherReconstruction.DiagonalNormalJoint
import HigherReconstruction.DiagonalNormalAnti
import HigherReconstruction.HHBarMonoBasis
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

def exteriorPart (k I : Type) [Field k] [DecidableEq I] (q : ℤ) :
    Submodule k (Exterior k I) :=
  if 0 ≤ q then exactX k I q.toNat else ⊥

omit [Fintype I] [CharZero k] in
theorem exterior_nat (a : ℕ) : exteriorPart k I (a:ℤ) = exactX k I a := by
  simp [exteriorPart]

theorem exterior_direct : iSupIndep (exteriorPart k I) := by
  intro p
  by_cases hp : 0 ≤ p
  · apply Submodule.disjoint_def.mpr
    intro z hz hz'
    rw [exteriorPart,if_pos hp] at hz
    apply Submodule.disjoint_def.mp (exact_independent (k:=k) (I:=I) p.toNat) z hz
    have m : (⨆ q, ⨆ (_ : q ≠ p),exteriorPart k I q) ≤
        ⨆ b, ⨆ (_ : b ≠ p.toNat),exactX k I b := by
      refine iSup_le fun q => iSup_le fun hq => ?_
      by_cases h : 0 ≤ q
      · rw [exteriorPart,if_pos h]
        exact le_iSup_of_le q.toNat (le_iSup_of_le (show q.toNat ≠ p.toNat by omega) le_rfl)
      · rw [exteriorPart,if_neg h];exact bot_le
    exact m hz'
  · rw [exteriorPart,if_neg hp];exact disjoint_bot_left

/-- The second grading counts exterior letters only. Arbitrary Laurent
coefficients are allowed in each piece, including at weight zero. -/
def exteriorBar (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] :
    Pieces k (Exterior k I) where
  G := exteriorPart k I
  direct := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top exterior_direct
    have L : (⨆ a,exactX k I a) ≤ ⨆ p,exteriorPart k I p :=
      iSup_le fun a => le_iSup_of_le (a:ℤ) (exterior_nat a).symm.le
    exact top_unique fun x _ => L (exact_decompose x)
  unit := by
    rw [exteriorPart,if_pos le_rfl];exact in_exact []
  times := by
    intro p q x y hx hy
    by_cases hp : 0 ≤ p
    · by_cases hq : 0 ≤ q
      · rw [exteriorPart,if_pos hp] at hx
        rw [exteriorPart,if_pos hq] at hy
        rw [exteriorPart,if_pos (by omega : 0 ≤ p+q),show (p+q).toNat = p.toNat+q.toNat by omega]
        exact exact_mul hx hy
      · rw [exteriorPart,if_neg hq,Submodule.mem_bot] at hy
        rw [hy,mul_zero];exact Submodule.zero_mem _
    · rw [exteriorPart,if_neg hp,Submodule.mem_bot] at hx
      rw [hx,zero_mul];exact Submodule.zero_mem _

theorem exterior_at (a : ℕ) : (exteriorBar k I).G (a:ℤ) = exactX k I a := exterior_nat a

theorem exterior_range {x : Exterior k I} {p : ℤ} (h : x ∈ (exteriorBar k I).G p) (e : x ≠ 0) :
    0 ≤ p ∧ p ≤ (Fintype.card I:ℤ) := by
  change x ∈ exteriorPart k I p at h
  unfold exteriorPart at h
  split at h
  · rename_i hp
    refine ⟨hp,?_⟩
    by_contra g;exact e (outside h (by omega))
  · rw [Submodule.mem_bot] at h;exact (e h).elim

theorem same_sign : (evenBar k I).sign = (exteriorBar k I).sign := by
  ext x
  refine HigherReconstruction.Characteristic.Residual.axes (R:=Periodic k) (I:=I)
    (fun z => (evenBar k I).sign z = (exteriorBar k I).sign z) ?_ ?_ ?_ ?_ x
  · dsimp only;rw [map_one,map_one]
  · intro u v h g;rw [map_add,map_add,h,g]
  · intro a u h
    have ha : algebraMap (Periodic k) (Exterior k I) a ∈ (exteriorBar k I).G 0 := HigherReconstruction.Characteristic.K.HExt.Unary.scalars a
    rw [Algebra.smul_def,map_mul,Small.sign_scalar,h,map_mul,Pieces.sign_at _ ha]
    simp [parity]
  · intro i u h
    have hi : theta k i ∈ (exteriorBar k I).G 1 := letter_exact i
    change (evenBar k I).sign (theta k i*u) = (exteriorBar k I).sign (theta k i*u)
    rw [map_mul,Small.sign_letter,h,map_mul,Pieces.sign_at _ hi]
    simp [parity]

theorem simultaneous : Components.Joint (evenBar k I).G (exteriorBar k I).G := by
  intro p x hx
  let P := Palette.choose k I
  have repr : Finsupp.linearCombination k P.basic (P.basic.repr x) = x :=
    P.basic.linearCombination_repr x
  rw [← repr,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Submodule.sum_mem
  intro z hz
  have h := P.evenFrame.support hx z hz
  change wt false P.g z+1=p at h
  apply Submodule.smul_mem
  apply le_iSup (fun q => (evenBar k I).G p ⊓ (exteriorBar k I).G q) (P.size z.1:ℤ)
  constructor
  · rw [← h];exact P.evenFrame.degree z
  · rw [exterior_at];exact P.evenFrame.order z

#print axioms exteriorBar
#print axioms exterior_range
#print axioms same_sign
#print axioms simultaneous
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
