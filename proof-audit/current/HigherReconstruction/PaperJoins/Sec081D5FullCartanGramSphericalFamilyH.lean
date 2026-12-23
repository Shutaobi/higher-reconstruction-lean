import HigherReconstruction.D5GeoCartan
import HigherReconstruction.D5GeoFrame
import Mathlib.Tactic.Ring

/-! A finite certificate for the marked affine D5 quadric.  All matrix
objects below are the usual 2 × 2 matrices over the actual commutative chart
ring.  No division by the spectral coordinate is made, even over a thickened
chart.  The five scalar trace reads in the last theorem are the horizontal
ranks/meshes, not an assumed equation or a chosen geometric isomorphism. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open Polynomial
universe u
variable {S : Type u} [CommRing S]
set_option maxRecDepth 8000
set_option maxHeartbeats 4800000

private def normLeft22 (b : Vec S) (t : S) : S :=
  b 0 ^ 2 + b 1 ^ 2 - t

private def normRight22 (b : Vec S) (t : S) : S :=
  t ^ 2 - (b 2 ^ 2 + b 3 ^ 2 + b 4 ^ 2)*t +
    (b 2 ^ 2*b 3 ^ 2 + b 2 ^ 2*b 4 ^ 2 + b 3 ^ 2*b 4 ^ 2)

private def spectralTail22 (b : Vec S) (t : S) : S :=
  ((b 0*b 1)^2 - t*normLeft22 b t)*normRight22 b t +
    (b 2*b 3*b 4)^2*normLeft22 b t

/-- Coefficient shift is applied to the polynomial variable before evaluating
at t; the chart ring and t require no non-zero-divisor hypotheses. -/
theorem originalFiveSpectralTail22 (b : Vec S) (t : S) :
    (familyG b).eval t =
      ((b 0*b 1)^2 - t*(b 0^2+b 1^2-t)) *
        (t^2-(b 2^2+b 3^2+b 4^2)*t+
          (b 2^2*b 3^2+b 2^2*b 4^2+b 3^2*b 4^2)) +
      (b 2*b 3*b 4)^2*(b 0^2+b 1^2-t) := by
  let q : Polynomial S := spectralTail22 (fun i => Polynomial.C (b i)) Polynomial.X
  have expand : familyF b =
      Polynomial.X*q + Polynomial.C (-((b 0*b 1)*(b 2*b 3*b 4))^2) := by
    unfold familyF
    rw [Fin.prod_univ_five]
    dsimp [q, spectralTail22, normLeft22, normRight22]
    simp only [map_neg, map_mul, map_pow]
    ring
  have equiv : familyG b = q := by
    apply Polynomial.ext
    intro n
    change (familyF b).divX.coeff n = q.coeff n
    rw [Polynomial.coeff_divX, expand, Polynomial.coeff_add, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_succ, add_zero]
  rw [equiv]
  simp [q, spectralTail22, normLeft22, normRight22]

/-- The signed Gram determinant on the two actual two-dimensional vertices.
Using doubled traces makes this an integral identity. -/
theorem originalTautTracelessGram22 (A L D : Matrix (Fin 2) (Fin 2) S)
    (hA : A.trace = 0) (hL : L.trace = 0) (hD : D.trace = 0) :
    2*(A*L*D).trace^2 =
      -(A*A).trace*(L*L).trace*(D*D).trace +
        (A*A).trace*(L*D).trace^2 + (L*L).trace*(A*D).trace^2 +
        (D*D).trace*(A*L).trace^2 - 2*(A*L).trace*(A*D).trace*(L*D).trace := by
  have endEntry (M : Matrix (Fin 2) (Fin 2) S) (h : M.trace = 0) :
      M 1 1 = -M 0 0 := by
    rw [Matrix.trace_fin_two] at h
    calc
      M 1 1 = M 0 0 + M 1 1 - M 0 0 := by ring
      _ = -M 0 0 := by rw [h, zero_sub]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    endEntry A hA, endEntry L hL, endEntry D hD]
  ring

/-- This is the manuscript's *original* Weyl.familyH, for every b, not
the equation of a different lift having the same special fibre.  In the
actual representation A=ΦΨ+b₂I, L=ZU−v₁u₁+b₀I and
D=Φ(plus qplus−minus qminus−b₄I)Ψ+b₃b₄ I. -/
theorem originalTautRankTwoFamilyH22
    (b : Vec S) (A L D : Matrix (Fin 2) (Fin 2) S)
    (Y half ii : S) (two : 2*half = 1) (iiSq : ii^2 = -1)
    (trA : A.trace=0) (trL : L.trace=0) (trD : D.trace=0)
    (aa : (A*A).trace=2*Y)
    (ll : (L*L).trace=2*(b 0^2+b 1^2-Y))
    (dd : (D*D).trace=2*(Y^2-(b 2^2+b 3^2+b 4^2)*Y+
      (b 2^2*b 3^2+b 2^2*b 4^2+b 3^2*b 4^2)))
    (al : (A*L).trace=2*(b 0*b 1))
    (ad : (A*D).trace=2*(b 2*b 3*b 4)) :
    familyH b (ii*(half*(A*L*D).trace)) Y (-(half*(L*D).trace)) = 0 := by
  let x := half*(A*L*D).trace
  let z := half*(L*D).trace
  have x₂ : (A*L*D).trace = 2*x := by
    change _ = 2*(half*_)
    rw [← mul_assoc, two, one_mul]
  have z₂ : (L*D).trace = 2*z := by
    change _ = 2*(half*_)
    rw [← mul_assoc, two, one_mul]
  have g := originalTautTracelessGram22 A L D trA trL trD
  rw [aa, ll, dd, al, ad, x₂, z₂] at g
  let rhs := Y*z^2-2*((b 0*b 1)*(b 2*b 3*b 4))*z+spectralTail22 b Y
  have equal8 : (8:S)*x^2=8*rhs := calc
    _ = 2*(2*x)^2 := by ring
    _ = _ := g
    _ = _ := by dsimp [rhs, spectralTail22, normLeft22, normRight22]; ring
  have inv8 : half^3*(8:S)=1 := calc
    _ = (2*half)^3 := by ring
    _ = 1 := by rw [two, one_pow]
  have exactSquare : x^2=rhs := calc
    _ = (half^3*(8:S))*x^2 := by rw [inv8, one_mul]
    _ = half^3*((8:S)*x^2) := mul_assoc _ _ _
    _ = half^3*(8*rhs) := congrArg (fun w : S => half^3*w) equal8
    _ = rhs := by rw [← mul_assoc, inv8, one_mul]
  have prodB : orbitProduct b = (b 0*b 1)*(b 2*b 3*b 4) := by
    change (∏ i : Fin 5, b i) = _
    rw [Fin.prod_univ_five]
    ring
  change (ii*x)^2+Y*(-z)^2+2*orbitProduct b*(-z)+(familyG b).eval Y=0
  rw [mul_pow, iiSq, exactSquare, prodB, originalFiveSpectralTail22]
  dsimp [rhs,spectralTail22,normLeft22,normRight22]
  ring

#print axioms originalFiveSpectralTail22
#print axioms originalTautTracelessGram22
#print axioms originalTautRankTwoFamilyH22
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end
