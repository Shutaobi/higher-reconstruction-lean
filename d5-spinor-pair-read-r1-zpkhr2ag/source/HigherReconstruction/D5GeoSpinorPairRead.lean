import HigherReconstruction.D5GeoSpinorDegreeSum

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorPairRead
open CovariantChart
open ReflectionCoeff (Index swapped swapped_false swapped_true)
open SpinorRecurrence (evenPair oddPair)
universe u
variable {K : Type u} [Field K]
local notation "S₀" => CoverSeries K
local notation "P₀" => MvPolynomial Bool K
local notation "U₀" => (coverU : S₀)
local notation "V₀" => (coverV : S₀)
local notation "W₀" => (w : S₀)
local notation "Y₀" => (coverY : S₀)
local notation "P₆" => ((cubeU : S₀)^2)
local notation "Q₆" => ((cubeV : S₀)^2)
local notation "C₀" => MvPowerSeries.C

private theorem monomial_word (d : Index) (c : K) :
    ((MvPolynomial.monomial d c : P₀) : S₀) =
      MvPowerSeries.C c * (U₀^(d false)*V₀^(d true)) := by
  have hd : Finsupp.single false (d false) + Finsupp.single true (d true) = d := by
    ext j
    cases j <;> simp
  change ((MvPolynomial.monomial d c : P₀) : S₀) =
    MvPowerSeries.C c * ((MvPowerSeries.X false)^(d false)*(MvPowerSeries.X true)^(d true))
  rw [MvPolynomial.coe_monomial,MvPowerSeries.X_pow_eq,MvPowerSeries.X_pow_eq,
    MvPowerSeries.monomial_mul_monomial,one_mul,hd]
  rw [←MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.monomial_mul_monomial,zero_add,mul_one]

private theorem w_expand (m : ℕ) : W₀^m = U₀^m*V₀^m := by
  rw [w,mul_pow]

private theorem p_expand (n : ℕ) : P₆^n = U₀^(6*n) := by
  calc
    _ = (U₀^3)^(2*n) := (pow_mul (U₀^3) 2 n).symm
    _ = U₀^(3*(2*n)) := (pow_mul U₀ 3 (2*n)).symm
    _ = _ := congrArg (fun i : ℕ => U₀^i) (Nat.mul_assoc 3 2 n).symm

private theorem q_expand (n : ℕ) : Q₆^n = V₀^(6*n) := by
  calc
    _ = (V₀^3)^(2*n) := (pow_mul (V₀^3) 2 n).symm
    _ = V₀^(3*(2*n)) := (pow_mul V₀ 3 (2*n)).symm
    _ = _ := congrArg (fun i : ℕ => V₀^i) (Nat.mul_assoc 3 2 n).symm

private theorem left_expand (m n : ℕ) : W₀^m*(P₆^n*cubeU) = U₀^(m+6*n+3)*V₀^m := by
  rw [w_expand m,p_expand n,pow_add U₀ (m+6*n) 3,pow_add U₀ m (6*n),cubeU]
  ring

private theorem right_expand (m n : ℕ) : W₀^m*(Q₆^n*cubeV) = U₀^m*V₀^(m+6*n+3) := by
  rw [w_expand m,q_expand n,pow_add V₀ (m+6*n) 3,pow_add V₀ m (6*n),cubeV]
  ring

def word (ell c : K) (d : Index) : S₀ :=
  ((MvPolynomial.monomial d c +
    MvPolynomial.monomial (swapped d) (ell*c*(-1 : K)^(d true))) : P₀)

private theorem word_read (ell c : K) (d : Index) (m n : ℕ)
    (dx : d false = m+6*n+3) (dy : d true=m) :
    word ell c d =
      C₀ c * (W₀^m * (P₆^n*cubeU + C₀ (ell*(-1 : K)^m)*(Q₆^n*cubeV))) := by
  unfold word
  rw [MvPolynomial.coe_add,monomial_word,monomial_word,swapped_false,swapped_true,
    dx,dy,←left_expand,←right_expand]
  simp only [map_mul]
  ring

theorem even_word (ell c : K) (d : Index) (k n : ℕ)
    (dx : d false=2*k+6*n+3) (dy : d true=2*k) :
    word ell c d = C₀ c * (Y₀^k * evenPair ell n) := by
  have hs : (-1 : K)^(2*k)=1 := by rw [pow_mul]; norm_num
  rw [word_read ell c d (2*k) n dx dy,hs,mul_one,pow_mul,←coverY,evenPair]

theorem odd_word (ell c : K) (d : Index) (k n : ℕ)
    (dx : d false=(2*k+1)+6*n+3) (dy : d true=2*k+1) :
    word ell c d = C₀ c * (Y₀^k * oddPair ell n) := by
  have hs : (-1 : K)^(2*k+1)= -1 := by rw [pow_succ,pow_mul]; norm_num
  rw [word_read ell c d (2*k+1) n dx dy,hs,pow_succ W₀ (2*k),pow_mul W₀ 2 k,
    ←coverY,oddPair,map_mul,map_neg,map_one]
  ring

#print axioms even_word
#print axioms odd_word
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorPairRead
end
