import HigherReconstruction.D5GeoSpinorPairRead
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorPivot
universe u
variable {K : Type u} [Field K]
local notation "A₀" => MvPolynomial Bool K
local notation "U₀" => (MvPolynomial.X false : A₀)
local notation "V₀" => (MvPolynomial.X true : A₀)
local notation "T₀" => (Polynomial.X : Polynomial K)

def hpoly : A₀ := (U₀^3)^2 + (V₀^3)^2
def ypoly : A₀ := (U₀*V₀)^2
def fpoly (ell : K) : A₀ := U₀^3 + MvPolynomial.C ell*V₀^3
def gpoly (ell : K) : A₀ := (U₀*V₀)*(U₀^3 - MvPolynomial.C ell*V₀^3)

/-- Evaluation at u=1,v=T on finite polynomials only. -/
def flat : A₀ →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun b : Bool => if b then T₀ else 1)

private theorem flat_u : flat U₀ = (1 : Polynomial K) := by simp [flat]
private theorem flat_v : flat V₀ = T₀ := by simp [flat]
private theorem flat_c (ell : K) : flat (MvPolynomial.C ell) = Polynomial.C ell := by
  simpa only [Polynomial.algebraMap_eq] using MvPolynomial.algHom_C flat ell

private theorem flat_h : flat (hpoly : A₀) = 1+T₀^6 := by
  simp only [hpoly,map_add,map_pow,flat_u,flat_v,one_pow,←pow_mul]

private theorem flat_y : flat (ypoly : A₀) = T₀^2 := by
  simp only [ypoly,map_pow,map_mul,flat_u,flat_v,one_mul]

theorem flat_F (ell : K) (i j : ℕ) :
    flat (hpoly^i*ypoly^j*fpoly ell) =
      T₀^(2*j)*((1+T₀^6)^i*(1+Polynomial.C ell*T₀^3)) := by
  simp only [fpoly,map_mul,map_add,map_pow,flat_u,flat_v,flat_c,flat_h,flat_y,one_pow,←pow_mul]
  ring

theorem flat_G (ell : K) (i j : ℕ) :
    flat (hpoly^i*ypoly^j*gpoly ell) =
      T₀^(2*j+1)*((1+T₀^6)^i*(1-Polynomial.C ell*T₀^3)) := by
  simp only [gpoly,map_mul,map_sub,map_pow,flat_u,flat_v,flat_c,flat_h,flat_y,one_pow,one_mul,←pow_mul,pow_succ]
  ring

private theorem tail_F (ell : K) (i : ℕ) :
    Polynomial.coeff ((1+T₀^6)^i*(1+Polynomial.C ell*T₀^3)) 0 = 1 := by
  have hz : Polynomial.constantCoeff T₀ = 0 := by
    change Polynomial.coeff T₀ 0 = 0
    simp
  change Polynomial.constantCoeff ((1+T₀^6)^i*(1+Polynomial.C ell*T₀^3)) = 1
  simp only [map_mul,map_pow,map_add,map_one,hz,zero_pow (by decide : (6 : ℕ) ≠ 0),
    zero_pow (by decide : (3 : ℕ) ≠ 0),mul_zero,add_zero,one_pow,mul_one]

private theorem tail_G (ell : K) (i : ℕ) :
    Polynomial.coeff ((1+T₀^6)^i*(1-Polynomial.C ell*T₀^3)) 0 = 1 := by
  have hz : Polynomial.constantCoeff T₀ = 0 := by
    change Polynomial.coeff T₀ 0 = 0
    simp
  change Polynomial.constantCoeff ((1+T₀^6)^i*(1-Polynomial.C ell*T₀^3)) = 1
  simp only [map_mul,map_pow,map_add,map_sub,map_one,hz,zero_pow (by decide : (6 : ℕ) ≠ 0),
    zero_pow (by decide : (3 : ℕ) ≠ 0),mul_zero,add_zero,sub_zero,one_pow,mul_one]

theorem lowest_F (ell : K) (i j : ℕ) :
    (∀ k < 2*j, (flat (hpoly^i*ypoly^j*fpoly ell)).coeff k=0) ∧
    (flat (hpoly^i*ypoly^j*fpoly ell)).coeff (2*j)=1 := by
  rw [flat_F]
  exact ⟨fun k hk => by rw [Polynomial.coeff_X_pow_mul',if_neg (Nat.not_le.mpr hk)],
    by rw [Polynomial.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,tail_F]⟩

theorem lowest_G (ell : K) (i j : ℕ) :
    (∀ k < 2*j+1, (flat (hpoly^i*ypoly^j*gpoly ell)).coeff k=0) ∧
    (flat (hpoly^i*ypoly^j*gpoly ell)).coeff (2*j+1)=1 := by
  rw [flat_G]
  exact ⟨fun k hk => by rw [Polynomial.coeff_X_pow_mul',if_neg (Nat.not_le.mpr hk)],
    by rw [Polynomial.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,tail_G]⟩

#print axioms flat_F
#print axioms flat_G
#print axioms lowest_F
#print axioms lowest_G
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorPivot
end
