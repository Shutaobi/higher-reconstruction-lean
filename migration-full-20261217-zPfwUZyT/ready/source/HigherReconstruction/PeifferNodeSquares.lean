import HigherReconstruction.PeifferNodeDouble

/-! # The even-even expansion u↦a² and v↦b² -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open PowerSeries
universe u
variable {k : Type u} [Field k]

def squares (k : Type u) [Field k] : Triple k →ₐ[k] Triple k where
  toFun x := stretch _ (PowerSeries.map (stretch _) x)
  map_add' := by intros; rw [map_add,map_add]
  map_mul' := by intros; rw [map_mul,map_mul]
  map_zero' := by rw [map_zero,map_zero]
  map_one' := by rw [map_one,map_one]
  commutes' := by
    intro c
    rw [PowerSeries.algebraMap_apply (A:=PowerSeries (O k)),
      PowerSeries.algebraMap_apply (A:=O k),map_C]
    change double (C (double (C _))) = _
    rw [double_const,double_const]

def t (k : Type u) [Field k] : Triple k := X*C X

theorem squares_X : squares k X = X*X := by
  change stretch _ (PowerSeries.map (stretch _) X) = _
  rw [map_X,stretch_X]

theorem squares_CX : squares k (C X) = C X * C X := by
  change stretch _ (PowerSeries.map (stretch _) (C X)) = _
  rw [map_C,stretch_X]
  exact (double_const _).trans (map_mul _ _ _)

theorem squares_product : squares k (X*C X) = t k*t k := by
  rw [map_mul,squares_X,squares_CX,t,mul_mul_mul_comm]

theorem stretch_neg {D : Type u} [CommRing D] (f : PowerSeries D) :
    rescale (-1) (stretch D f) = stretch D f := by
  ext n : 1
  rw [coeff_rescale]
  change (-1:D)^n * coeff n (double f) = coeff n (double f)
  rcases parity n with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [pow_mul,neg_one_sq,one_pow,one_mul]
  · rw [double_odd,mul_zero]

theorem sq_even (x : Triple k) (i : ℕ) :
    coeff (2*i) (squares k x) = stretch (O k) (coeff i x) := by
  change coeff (2*i) (double (PowerSeries.map (stretch _) x)) = _
  rw [double_even,coeff_map]

theorem sq_odd (x : Triple k) (i : ℕ) :
    coeff (2*i+1) (squares k x) = 0 := double_odd (PowerSeries.map (stretch _) x) i

theorem fixed_squares (x : Triple k) : negBoth k (squares k x) = squares k x := by
  ext n : 1
  rw [neg_coeff]
  rcases parity n with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [sq_even,pow_mul,neg_one_sq,one_pow,one_mul,stretch_neg]
  · rw [sq_odd,map_zero,mul_zero]

theorem fixed_t : negBoth k (t k) = t k := by
  rw [t,map_mul,neg_X,neg_C,rescale_neg_one_X,map_neg,neg_mul_neg]

def parityPair (x y : Triple k) : Triple k := squares k x+t k*squares k y

theorem expand_fixed (x y : Triple k) : negBoth k (parityPair x y) = parityPair x y := by
  rw [parityPair,map_add,map_mul,fixed_squares,fixed_t,fixed_squares]

theorem expand_even (x y : Triple k) (i : ℕ) :
    coeff (2*i) (parityPair x y) = double (coeff i x) := by
  rw [parityPair,t,map_add,sq_even,mul_assoc]
  cases i with
  | zero => rw [Nat.mul_zero,coeff_zero_X_mul,add_zero]; rfl
  | succ i =>
    rw [show 2*(i+1)=2*i+1+1 by omega,coeff_succ_X_mul,coeff_C_mul,sq_odd,mul_zero,
      add_zero]; rfl

theorem expand_odd (x y : Triple k) (i : ℕ) :
    coeff (2*i+1) (parityPair x y) = X*double (coeff i y) := by
  rw [parityPair,t,map_add,sq_odd,zero_add,mul_assoc,coeff_succ_X_mul,coeff_C_mul,sq_even]
  rfl

#print axioms expand_even
#print axioms expand_odd
end HigherReconstruction.ResidueDual.Node
