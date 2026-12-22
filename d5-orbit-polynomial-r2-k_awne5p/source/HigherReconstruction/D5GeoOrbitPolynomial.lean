import HigherReconstruction.D5GeoCovariantChart

/-! The displayed finite binary-dihedral orbits have explicit source
polynomials in the literal D5 quotient. This does not classify the
support of arbitrary fixed polynomials or identify completed rings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.OrbitPolynomial
open Chart (Axis Ring3)
open CovariantChart
universe u
variable {K : Type u} [Field K]

local notation "S₀" => CoverSeries K
local notation "A₀" => MvPolynomial Axis K
local notation "P₆" => ((cubeU : S₀)^2)
local notation "Q₆" => ((cubeV : S₀)^2)
local notation "Xₚ" => (MvPolynomial.X Axis.x : A₀)
local notation "Yₚ" => (MvPolynomial.X Axis.u : A₀)
local notation "Zₚ" => (MvPolynomial.X Axis.z : A₀)

private theorem refP : reflection P₆ = Q₆ := by
  simp only [map_pow,ref_cubeU,neg_sq]
private theorem refQ : reflection Q₆ = P₆ := by
  simp only [map_pow,ref_cubeV]

/-- On the two actual monomials, swapping introduces precisely (-1)^m. -/
theorem reflection_pair (m n : ℕ) :
    reflection ((w : S₀)^m*P₆^n) = (-1 : S₀)^m*((w : S₀)^m*Q₆^n) ∧
    reflection ((w : S₀)^m*Q₆^n) = (-1 : S₀)^m*((w : S₀)^m*P₆^n) := by
  have negW : -(w : S₀) = (-1)*w := by ring
  constructor
  · calc
      reflection ((w : S₀)^m*P₆^n) = (-(w : S₀))^m * Q₆^n := by
        rw [map_mul,map_pow,map_pow,ref_w,refP]
      _ = _ := by rw [negW,mul_pow,mul_assoc]
  · calc
      reflection ((w : S₀)^m*Q₆^n) = (-(w : S₀))^m * P₆^n := by
        rw [map_mul,map_pow,map_pow,ref_w,refQ]
      _ = _ := by rw [negW,mul_pow,mul_assoc]

private def seriesPoly : A₀ →ₐ[K] Ring3 K :=
  { MvPolynomial.coeToMvPowerSeries.ringHom with
    commutes' := fun c => by
      change ((MvPolynomial.C c : A₀) : Ring3 K) = _
      rw [MvPolynomial.coe_C,MvPowerSeries.c_eq_algebraMap] }

def readPolynomial : A₀ →ₐ[K] Fibre.RingOf (Surface.surf : Ring3 K) :=
  (Ideal.Quotient.mkₐ K (Ideal.span {(Surface.surf : Ring3 K)})).comp seriesPoly

private def evalPoly (ι : K) : A₀ →ₐ[K] S₀ := MvPolynomial.aeval (coordinates ι)
private theorem eval_X (ι : K) : evalPoly ι Xₚ = coverX := MvPolynomial.aeval_X _ _
private theorem eval_Y (ι : K) : evalPoly ι Yₚ = coverY := MvPolynomial.aeval_X _ _
private theorem eval_Z (ι : K) : evalPoly ι Zₚ = coverZ ι := MvPolynomial.aeval_X _ _
private theorem eval_C (ι c : K) : evalPoly ι (MvPolynomial.C c) = MvPowerSeries.C c := by
  rw [MvPolynomial.algHom_C,MvPowerSeries.c_eq_algebraMap]

variable [CharZero K]
private theorem eval_on (ι : K) (hi : ι^2 = -1) (f : A₀) :
    onCentral ι hi (readPolynomial f) = evalPoly ι f := by
  have e : (onCentral ι hi).comp readPolynomial = evalPoly ι := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,evalPoly,MvPolynomial.aeval_X]
    change ambient ι ((MvPolynomial.X j : A₀) : Ring3 K) = coordinates ι j
    rw [MvPolynomial.coe_X,ambient_axis]
  exact DFunLike.congr_fun e f

private theorem twoHalf : (2 : S₀)*half = 1 := by
  unfold half
  have hc : (2 : S₀) = MvPowerSeries.C (2:K) := (map_ofNat _ _).symm
  rw [hc,←map_mul,mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0),map_one]

omit [CharZero K] in
private theorem product_read : P₆*Q₆ = (coverY : S₀)^3 := by
  have e : (cubeU : S₀)*cubeV = w^3 := (mul_pow coverU coverV 3).symm
  rw [←mul_pow,e,coverY]
  ring

private theorem X_double : (2 : S₀)*coverX = (w : S₀) * (P₆-Q₆) := by
  calc
    _ = ((2 : S₀)*half)*w*(P₆-Q₆) := by unfold coverX hDiff; ring
    _ = _ := by rw [twoHalf,one_mul]

private def hPolynomial (ι : K) : A₀ := -(2 : A₀) * MvPolynomial.C ι * Zₚ
private theorem H_read (ι : K) (hi : ι^2 = -1) : evalPoly ι (hPolynomial ι) = P₆+Q₆ := by
  have hi' : (MvPowerSeries.C ι : S₀)^2 = -1 := by rw [←map_pow,hi,map_neg,map_one]
  calc
    _ = -((2 : S₀)*half)*(MvPowerSeries.C ι)^2*hSum := by
      simp only [hPolynomial,map_mul,map_neg,map_ofNat,eval_C,eval_Z,coverZ]
      ring
    _ = _ := by rw [twoHalf,hi']; unfold hSum; ring

private def recurrence (h y init₀ init₁ : A₀) : ℕ → A₀
  | 0 => init₀
  | 1 => init₁
  | n+2 => h * recurrence h y init₀ init₁ (n+1) - y * recurrence h y init₀ init₁ n

def symmetric (ι : K) : ℕ → A₀ := recurrence (hPolynomial ι) (Yₚ^3) 2 (hPolynomial ι)
def antisymmetric (ι : K) : ℕ → A₀ := recurrence (hPolynomial ι) (Yₚ^3) 0 1

private theorem sym_read (ι : K) (hi : ι^2 = -1) (n : ℕ) :
    evalPoly ι (symmetric ι n) = P₆^n+Q₆^n := by
  unfold symmetric
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [recurrence,map_ofNat,pow_zero]
    norm_num
  | one =>
    change evalPoly ι (hPolynomial ι) = P₆^1+Q₆^1
    simpa only [pow_one] using H_read ι hi
  | more n ih ih' =>
    simp only [recurrence,map_sub,map_mul,map_pow,H_read ι hi,eval_Y,ih,ih']
    rw [←product_read,pow_add P₆ n 2,pow_add Q₆ n 2,pow_succ P₆ n,pow_succ Q₆ n]
    ring

private theorem skew_read (ι : K) (hi : ι^2 = -1) (n : ℕ) :
    (P₆-Q₆)*evalPoly ι (antisymmetric ι n) = P₆^n-Q₆^n := by
  unfold antisymmetric
  induction n using Nat.twoStepInduction with
  | zero => simp only [recurrence,map_zero,mul_zero,pow_zero,sub_self]
  | one => simp only [recurrence,map_one,mul_one,pow_one]
  | more n ih ih' =>
    simp only [recurrence,map_sub,map_mul,map_pow,H_read ι hi,eval_Y]
    rw [←product_read]
    let r := recurrence (hPolynomial ι) (Yₚ^3) 0 1
    change (P₆-Q₆)*((P₆+Q₆)*evalPoly ι (r (n+1)) - (P₆*Q₆)*evalPoly ι (r n)) = _
    calc
      _ = (P₆+Q₆)*((P₆-Q₆)*evalPoly ι (r (n+1))) -
          (P₆*Q₆)*((P₆-Q₆)*evalPoly ι (r n)) := by ring
      _ = _ := by
        have h₀ : (P₆-Q₆)*evalPoly ι (r n) = P₆^n-Q₆^n := ih
        have h₁ : (P₆-Q₆)*evalPoly ι (r (n+1)) = P₆^(n+1)-Q₆^(n+1) := ih'
        rw [h₀,h₁,pow_add P₆ n 2,pow_add Q₆ n 2,pow_succ P₆ n,pow_succ Q₆ n]
        ring

theorem diagonal_read (ι : K) (hi : ι^2 = -1) (m : ℕ) :
    onCentral ι hi (readPolynomial (Yₚ^m)) = (w : S₀)^(2*m) := by
  rw [eval_on,map_pow,eval_Y,coverY,pow_mul]

theorem even_read (ι : K) (hi : ι^2 = -1) (m n : ℕ) :
    onCentral ι hi (readPolynomial (Yₚ^m * symmetric ι n)) =
      (w : S₀)^(2*m)*(P₆^n+Q₆^n) := by
  rw [eval_on,map_mul,map_pow,eval_Y,sym_read ι hi,coverY,pow_mul]

theorem odd_read (ι : K) (hi : ι^2 = -1) (m n : ℕ) :
    onCentral ι hi (readPolynomial ((2 : A₀)*Xₚ*Yₚ^m*antisymmetric ι n)) =
      (w : S₀)^(2*m+1)*(P₆^n-Q₆^n) := by
  rw [eval_on]
  simp only [map_mul,map_pow,map_ofNat,eval_X,eval_Y]
  rw [X_double]
  calc
    _ = (w : S₀)^(2*m+1)*((P₆-Q₆)*evalPoly ι (antisymmetric ι n)) := by
      rw [coverY,pow_succ (w : S₀) (2*m),pow_mul (w : S₀) 2 m]
      ring
    _ = _ := by rw [skew_read ι hi]

#print axioms reflection_pair
#print axioms diagonal_read
#print axioms even_read
#print axioms odd_read

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.OrbitPolynomial
end
