import D5ActualCentralMcKayD5InvariantOrigin

/-! The two spin eigengenerators in the binary-dihedral normal
form, with the original H₀ signs. The anti-invariant coefficient
(d = a⁶-b⁶) reduces to the two generators without dividing a
coordinate or assuming independence of generators. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
variable {R : Type*} [CommRing R]

def spinPlus (a b i : R) := a ^ 3 + i * b ^ 3
def spinMinus (a b i : R) := a ^ 3 - i * b ^ 3

theorem spin_product (a b i : R) (hi : i ^ 2 = -1) :
    spinPlus a b i * spinMinus a b i = a ^ 6 + b ^ 6 := by
  calc
    _ = a ^ 6 - i ^ 2 * b ^ 6 := by unfold spinPlus spinMinus; ring
    _ = _ := by rw [hi, neg_one_mul, sub_neg_eq_add]

theorem spinPlus_square_invariant (a b i half : R) (hi : i ^ 2 = -1) (hh : 2 * half = 1) :
    invariantX a b half + i * invariantZ a b ^ 2 = half * (a * b) * spinPlus a b i ^ 2 := by
  calc
    _ = half * (a * b) * (a ^ 6 - b ^ 6) + (2 * half) * (i * (a * b) ^ 4) := by
      rw [hh, one_mul]
      unfold invariantX invariantZ
      ring
    _ = half * (a * b) * (a ^ 6 + 2 * i * (a * b) ^ 3 + i ^ 2 * b ^ 6) := by
      rw [hi]
      ring
    _ = _ := by unfold spinPlus; ring

theorem spinMinus_square_invariant (a b i half : R) (hi : i ^ 2 = -1) (hh : 2 * half = 1) :
    invariantX a b half - i * invariantZ a b ^ 2 = half * (a * b) * spinMinus a b i ^ 2 := by
  calc
    _ = half * (a * b) * (a ^ 6 - b ^ 6) - (2 * half) * (i * (a * b) ^ 4) := by
      rw [hh, one_mul]
      unfold invariantX invariantZ
      ring
    _ = half * (a * b) * (a ^ 6 - 2 * i * (a * b) ^ 3 + i ^ 2 * b ^ 6) := by
      rw [hi]
      ring
    _ = _ := by unfold spinMinus; ring

theorem spinPlus_antiCoeff (a b i : R) (hi : i ^ 2 = -1) :
    (a ^ 6 - b ^ 6) * spinPlus a b i =
      (a ^ 6 + b ^ 6) * spinMinus a b i + 2 * i * (a * b) ^ 3 * spinPlus a b i := by
  calc
    _ = (a ^ 6 + b ^ 6) * spinMinus a b i + 2 * i * (a * b) ^ 3 * spinPlus a b i -
        2 * (i ^ 2 + 1) * a ^ 3 * b ^ 6 := by unfold spinPlus spinMinus; ring
    _ = _ := by rw [hi, neg_add_cancel, mul_zero, zero_mul, zero_mul, sub_zero]

theorem spinMinus_antiCoeff (a b i : R) (hi : i ^ 2 = -1) :
    (a ^ 6 - b ^ 6) * spinMinus a b i =
      (a ^ 6 + b ^ 6) * spinPlus a b i - 2 * i * (a * b) ^ 3 * spinMinus a b i := by
  calc
    _ = (a ^ 6 + b ^ 6) * spinPlus a b i - 2 * i * (a * b) ^ 3 * spinMinus a b i -
        2 * (i ^ 2 + 1) * a ^ 3 * b ^ 6 := by unfold spinPlus spinMinus; ring
    _ = _ := by rw [hi, neg_add_cancel, mul_zero, zero_mul, zero_mul, sub_zero]

theorem spinPlus_generation_read (a b i x y z : R) (hi : i ^ 2 = -1) :
    x * spinPlus a b i + (y * (a * b) + z * (a ^ 6 - b ^ 6)) * spinMinus a b i =
      (x + z * (a ^ 6 + b ^ 6)) * spinPlus a b i +
      (y - 2 * i * z * (a * b) ^ 2) * ((a * b) * spinMinus a b i) := by
  calc
    _ = x * spinPlus a b i + (y * (a * b)) * spinMinus a b i +
        z * ((a ^ 6 - b ^ 6) * spinMinus a b i) := by ring
    _ = _ := by rw [spinMinus_antiCoeff a b i hi]; ring

theorem spinMinus_generation_read (a b i x y z : R) (hi : i ^ 2 = -1) :
    x * spinMinus a b i + (y * (a * b) + z * (a ^ 6 - b ^ 6)) * spinPlus a b i =
      (x + z * (a ^ 6 + b ^ 6)) * spinMinus a b i +
      (y + 2 * i * z * (a * b) ^ 2) * ((a * b) * spinPlus a b i) := by
  calc
    _ = x * spinMinus a b i + (y * (a * b)) * spinPlus a b i +
        z * ((a ^ 6 - b ^ 6) * spinPlus a b i) := by ring
    _ = _ := by rw [spinPlus_antiCoeff a b i hi]; ring

#print axioms spin_product
#print axioms spinPlus_square_invariant
#print axioms spinMinus_square_invariant
#print axioms spinPlus_generation_read
#print axioms spinMinus_generation_read
end HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
