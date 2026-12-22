import HigherReconstruction.DiagonalSignedChooseFrameOperations31

/-! The ordinary raw letters inherit the entire strict dg algebra law,
with signs coming from the original unsuspended degree. No cochain
statement or any formality input is used to construct this frame. -/

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.ChooseFrame31
open BarTriangular BarCoderivation
universe u v
variable {k : Type u} [Field k]
variable (U : DiagonalDGA.Algebra.{u,max u v} k)
set_option maxHeartbeats 1250000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 130000

theorem letter31_encode (i : BasisIndex31 U) :
    letter₀ k i = encode31 U i.1 (basis31 U i.1 i.2) :=
  (encode31_basis U i.1 i.2).symm

theorem rawD31_square (x : Carrier31 U) : rawD31 U (rawD31 U x) = 0 := by
  induction x using letter_ind with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | smul c i hi =>
      change rawD31 U (rawD31 U (c • letter₀ k i)) = 0
      rw [map_smul,map_smul,hi,smul_zero]
  | basis i => simp only [letter31_encode U i,rawD31_encode,U.c.dd,map_zero]

theorem rawM31_assoc (x y z : Carrier31 U) :
    rawM31 U (rawM31 U x y) z = rawM31 U x (rawM31 U y z) := by
  induction x using letter_ind with
  | zero => simp
  | add x x' hx hx' => simp only [map_add,LinearMap.add_apply,hx,hx']
  | smul c i hi => simp only [map_smul,LinearMap.smul_apply,hi]
  | basis i =>
    induction y using letter_ind with
    | zero => simp
    | add y y' hy hy' => simp only [map_add,LinearMap.add_apply,hy,hy']
    | smul c j hj => simp only [map_smul,LinearMap.smul_apply,hj]
    | basis j =>
      induction z using letter_ind with
      | zero => simp
      | add z z' hz hz' => simp only [map_add,hz,hz']
      | smul c l hl => simp only [map_smul,hl]
      | basis l =>
        let X := basis31 U i.1 i.2
        let Y := basis31 U j.1 j.2
        let Z := basis31 U l.1 l.2
        rw [letter31_encode U i,letter31_encode U j,letter31_encode U l]
        calc
          _ = encode31 U ((i.1+j.1)+l.1) (U.m rfl (U.m rfl X Y) Z) := by
            simp only [rawM31_encode]
            rfl
          _ = encode31 U ((i.1+j.1)+l.1)
              (U.m (show i.1+(j.1+l.1)=(i.1+j.1)+l.1 by omega) X (U.m rfl Y Z)) :=
            congrArg (encode31 U _) (U.assoc rfl rfl X Y Z)
          _ = _ := by
            rw [← rawM31_encode_eq U (show i.1+(j.1+l.1)=(i.1+j.1)+l.1 by omega) X (U.m rfl Y Z),
              ← rawM31_encode U Y Z]

open DiagonalWeights in
theorem rawM31_leibniz (i : BasisIndex31 U) (y : Carrier31 U) :
    rawD31 U (rawM31 U (Finsupp.single i 1) y) =
      rawM31 U (rawD31 U (Finsupp.single i 1)) y +
        koszulSign k (grade31 U i+1) • rawM31 U (Finsupp.single i 1) (rawD31 U y) := by
  induction y using letter_ind with
  | zero => simp
  | add y y' hy hy' =>
      simp only [map_add,smul_add,hy,hy']
      exact add_add_add_comm _ _ _ _
  | smul c j hj =>
      simp only [map_smul,hj,smul_add,smul_comm c (koszulSign k (grade31 U i+1))]
  | basis j =>
      let X := basis31 U i.1 i.2
      let Y := basis31 U j.1 j.2
      have hi : (Finsupp.single i 1 : Carrier31 U) = encode31 U i.1 X :=
        (encode31_basis U i.1 i.2).symm
      rw [hi, letter31_encode U j, rawM31_encode, rawD31_encode, rawD31_encode, rawD31_encode]
      rw [U.leibniz rfl X Y,map_add,twist_map,twist_as_sign (k:=k),
        ← rawM31_encode_eq U (show (i.1+1)+j.1=(i.1+j.1)+1 by omega) (U.c.d i.1 X) Y,
        ← rawM31_encode_eq U (show i.1+(j.1+1)=(i.1+j.1)+1 by omega) X (U.c.d j.1 Y)]
      simp only [grade31,sub_add_cancel]
      rfl

def chosenRawDG31 : RawDG k (grade31 U) where
  d := rawD31 U
  mul := rawM31 U
  d_grade := rawD31_degree U
  mul_grade := rawM31_degree U
  sq := rawD31_square U
  assoc := rawM31_assoc U
  leibniz := rawM31_leibniz U

def chosenFrame31 : Frame (chosenRawDG31 U) U where
  encode := encode31 U
  grade := fun {_} => encode31_grade U _
  onto := fun {_ _} => encode31_onto U _
  injective := encode31_injective U
  d := fun {_} x => (rawD31_encode U x).symm
  mul := fun e x y => (rawM31_encode_eq U e x y).symm

#print axioms rawD31_square
#print axioms rawM31_assoc
#print axioms rawM31_leibniz
#print axioms chosenRawDG31
#print axioms chosenFrame31
end HigherReconstruction.Characteristic.DiagonalBar.ChooseFrame31
end
