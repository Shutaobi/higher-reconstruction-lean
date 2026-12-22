import HigherReconstruction.HHAngularGraphGround
import HigherReconstruction.DiagonalAngularFaceTwoOrientation

/-! Algebraic first jet of the actual CF bundle trivialization
(a,s,x) ↦ (a+i s, a+s z₂, …, a+s x_m), with the printed parameter order
da,ds followed by the actual chart slots. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped BigOperators Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ}
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 130000

abbrev CFAffineSlot31 (b m : ℕ) := Fin 2 ⊕ Slot b m

def cfGaugeTranslateCoordinate31 : Slot b m → K
  | .inl (_,false) => 1
  | .inl (_,true) => 0
  | .inr _ => 1

def cfGaugeTrivializationCoord31 (a s : K) (x : Chart K b m) : CFAffineSlot31 b m → K
  | .inl i => Fin.cases a (fun _ => s) i
  | .inr j => cfGaugeTranslateCoordinate31 j * a + s * x j

def cfGaugeTrivializationJet31 (s : K) (x : Chart K b m)
    (v : CFAffineSlot31 b m → K) : CFAffineSlot31 b m → K
  | .inl i => v (.inl i)
  | .inr j => cfGaugeTranslateCoordinate31 j * v (.inl 0) + x j * v (.inl 1) + s * v (.inr j)

def cfGaugeTrivializationRem31 (v : CFAffineSlot31 b m → K) : CFAffineSlot31 b m → K
  | .inl _ => 0
  | .inr j => v (.inl 1) * v (.inr j)

theorem cfGaugeTrivialization_expansion31 (a s ε : K) (x : Chart K b m)
    (v : CFAffineSlot31 b m → K) (j : CFAffineSlot31 b m) :
    cfGaugeTrivializationCoord31 (a+ε*v (.inl 0)) (s+ε*v (.inl 1))
        (fun j => x j + ε*v (.inr j)) j =
      cfGaugeTrivializationCoord31 a s x j + ε*cfGaugeTrivializationJet31 s x v j +
        ε^2*cfGaugeTrivializationRem31 v j := by
  cases j with
  | inl i =>
    fin_cases i
    · simp [cfGaugeTrivializationCoord31,cfGaugeTrivializationJet31,cfGaugeTrivializationRem31]
    · simp [cfGaugeTrivializationCoord31,cfGaugeTrivializationJet31,cfGaugeTrivializationRem31]
      rfl
  | inr j =>
    simp only [cfGaugeTrivializationCoord31,cfGaugeTrivializationJet31,cfGaugeTrivializationRem31]
    ring

def cfGaugeJacobian31 (s : K) (x : Chart K b m) :
    Matrix (CFAffineSlot31 b m) (CFAffineSlot31 b m) K :=
  Matrix.of fun i j => cfGaugeTrivializationJet31 s x (Pi.single j 1) i

theorem cfGaugeJacobian_block31 (s : K) (x : Chart K b m) :
    cfGaugeJacobian31 s x =
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) K) 0
        (Matrix.of (fun j i => Fin.cases (cfGaugeTranslateCoordinate31 j) (fun _ => x j) i))
        (Matrix.diagonal (fun _ => s)) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · by_cases h : i = j
    · subst j
      simp [cfGaugeJacobian31,cfGaugeTrivializationJet31,Matrix.fromBlocks]
    · simp [cfGaugeJacobian31,cfGaugeTrivializationJet31,Matrix.fromBlocks,h]
  · simp [cfGaugeJacobian31,cfGaugeTrivializationJet31,Matrix.fromBlocks,Pi.single_apply]
  · fin_cases j
    · simp [cfGaugeJacobian31,cfGaugeTrivializationJet31,Matrix.fromBlocks,Pi.single_apply]
    · simp [cfGaugeJacobian31,cfGaugeTrivializationJet31,Matrix.fromBlocks,Pi.single_apply]
      rfl
  · by_cases h : i = j
    · subst j
      simp [cfGaugeJacobian31,cfGaugeTrivializationJet31,Matrix.fromBlocks,Pi.single_apply]
    · simp [cfGaugeJacobian31,cfGaugeTrivializationJet31,Matrix.fromBlocks,
        Pi.single_apply,h]

theorem cfGaugeJacobian_det31 (s : K) (x : Chart K b m) :
    (cfGaugeJacobian31 s x).det = s ^ Fintype.card (Slot b m) := by
  rw [cfGaugeJacobian_block31,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul,
    Matrix.det_diagonal,Finset.prod_const,Finset.card_univ]

theorem cfGaugeJacobian_positive31 [LinearOrder K] [IsStrictOrderedRing K]
    {s : K} (h : 0 < s) (x : Chart K b m) : 0 < (cfGaugeJacobian31 s x).det := by
  rw [cfGaugeJacobian_det31]
  exact pow_pos h _

#print axioms cfGaugeTrivialization_expansion31
#print axioms cfGaugeJacobian_block31
#print axioms cfGaugeJacobian_det31
#print axioms cfGaugeJacobian_positive31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
