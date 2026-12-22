import HigherReconstruction.D5GeoCovariantChart
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Max

/-!
A triangular coefficient check for one finite homogeneous normal slice.
The zero hypothesis is through the already fixed map of the actual D5
quotient, not through a chosen comparison. No formal completion is used.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.PolynomialKernel

open Chart (Axis Ring3)
open CovariantChart (coordinates ambient ambient_axis onCentral)
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

abbrev NormalIndex := Bool × ℕ × ℕ
def weight (t : NormalIndex) : ℕ := 8*t.1.toNat + 4*t.2.1 + 6*t.2.2
def pivot (t : NormalIndex) : ℕ := 2*t.2.1 + t.1.toNat

def normal (t : NormalIndex) : MvPolynomial Axis K :=
  (MvPolynomial.X Axis.x)^t.1.toNat * (MvPolynomial.X Axis.u)^t.2.1 *
    (MvPolynomial.X Axis.z)^t.2.2

private def psPoly {σ : Type} : MvPolynomial σ K →ₐ[K] MvPowerSeries σ K :=
  { MvPolynomial.coeToMvPowerSeries.ringHom with
    commutes' := fun a => by
      change ((MvPolynomial.C a : MvPolynomial σ K) : MvPowerSeries σ K) = _
      rw [MvPolynomial.coe_C,MvPowerSeries.c_eq_algebraMap] }

@[simp] private theorem psPoly_X {σ : Type} (j : σ) :
    psPoly (MvPolynomial.X j : MvPolynomial σ K) = MvPowerSeries.X j :=
  MvPolynomial.coe_X j

@[simp] private theorem psPoly_C {σ : Type} (a : K) :
    psPoly (MvPolynomial.C a : MvPolynomial σ K) = MvPowerSeries.C a :=
  MvPolynomial.coe_C a

local notation "U" => (MvPolynomial.X false : MvPolynomial Bool K)
local notation "V₀" => (MvPolynomial.X true : MvPolynomial Bool K)
local notation "T" => (Polynomial.X : Polynomial K)

private def polyCoord (ι : K) : Axis → MvPolynomial Bool K
  | .x => MvPolynomial.C ((2:K)⁻¹) * (U*V₀) * ((U^3)^2-(V₀^3)^2)
  | .u => (U*V₀)^2
  | .z => MvPolynomial.C ((2:K)⁻¹) * MvPolynomial.C ι * ((U^3)^2+(V₀^3)^2)

private def polyEval (ι : K) : MvPolynomial Axis K →ₐ[K] MvPolynomial Bool K :=
  MvPolynomial.aeval (polyCoord ι)

private theorem poly_map (ι : K) :
    (ambient ι).comp (psPoly (σ:=Axis)) = (psPoly (σ:=Bool)).comp (polyEval ι) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply,psPoly_X,ambient_axis,polyEval,MvPolynomial.aeval_X]
  cases j <;>
    simp [polyCoord,coordinates,CovariantChart.coverX,CovariantChart.coverY,
      CovariantChart.coverZ,CovariantChart.half,CovariantChart.hSum,CovariantChart.hDiff,
      CovariantChart.w,CovariantChart.cubeU,CovariantChart.cubeV,
      CovariantChart.coverU,CovariantChart.coverV,MvPowerSeries.c_eq_algebraMap]

private def dehom : MvPolynomial Bool K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun b : Bool => if b then T else 1)

private def flat (ι : K) : MvPolynomial Axis K →ₐ[K] Polynomial K :=
  dehom.comp (polyEval ι)

private theorem flat_C (ι a : K) : flat ι (MvPolynomial.C a) = Polynomial.C a := by
  simpa only [Polynomial.algebraMap_eq] using MvPolynomial.algHom_C (flat ι) a

private theorem dehom_u : dehom U = (1 : Polynomial K) := by simp [dehom]
private theorem dehom_v : dehom V₀ = T := by simp [dehom]
private theorem dehom_c (a : K) : dehom (MvPolynomial.C a) = Polynomial.C a := by
  simpa only [Polynomial.algebraMap_eq] using MvPolynomial.algHom_C dehom a

private theorem cover_pow : (T^3)^2 = T^6 := by rw [←pow_mul]

private theorem flat_X (ι : K) :
    flat ι (MvPolynomial.X Axis.x) = Polynomial.C ((2:K)⁻¹) * (T*(1-T^6)) := by
  simp only [flat,AlgHom.comp_apply,polyEval,MvPolynomial.aeval_X,polyCoord,map_mul,map_sub,map_pow,
    dehom_u,dehom_v,dehom_c,one_mul,one_pow,cover_pow,mul_assoc]

private theorem flat_Y (ι : K) : flat ι (MvPolynomial.X Axis.u) = T^2 := by
  simp [flat,dehom,polyEval,polyCoord]

private theorem flat_Z (ι : K) :
    flat ι (MvPolynomial.X Axis.z) =
      Polynomial.C (((2:K)⁻¹)*ι) * (1+T^6) := by
  simp only [flat,AlgHom.comp_apply,polyEval,MvPolynomial.aeval_X,polyCoord,map_mul,map_add,map_pow,
    dehom_u,dehom_v,dehom_c,one_pow,cover_pow,Polynomial.C_mul]

private def amp (ι : K) (t : NormalIndex) : K :=
  ((2:K)⁻¹)^t.1.toNat * (((2:K)⁻¹)*ι)^t.2.2
private def tail (t : NormalIndex) : Polynomial K :=
  (1-T^6)^t.1.toNat * (1+T^6)^t.2.2

private theorem flat_normal (ι : K) (t : NormalIndex) :
    flat ι (normal t) = Polynomial.C (amp ι t) * (T^(pivot t) * tail t) := by
  have powers : T^t.1.toNat * (T^2)^t.2.1 = T^(pivot t) := by
    rw [←pow_mul,←pow_add,pivot,Nat.add_comm]
  simp only [normal,map_mul,map_pow,flat_X,flat_Y,flat_Z]
  calc
    _ = (Polynomial.C ((2:K)⁻¹)^t.1.toNat *
          Polynomial.C (((2:K)⁻¹)*ι)^t.2.2) *
        ((T^t.1.toNat*(T^2)^t.2.1) * tail t) := by
      unfold tail
      simp only [Polynomial.C_mul,mul_pow]
      ring
    _ = _ := by rw [powers,←Polynomial.C_pow,←Polynomial.C_pow,←Polynomial.C_mul,amp]

private theorem tail_const (t : NormalIndex) : (tail (K:=K) t).coeff 0 = 1 := by
  have ht : Polynomial.constantCoeff T = 0 := by
    change Polynomial.coeff T 0 = 0
    simp
  change Polynomial.constantCoeff (tail (K:=K) t) = 1
  simp only [tail,map_mul,map_pow,map_sub,map_add,map_one,ht,
    zero_pow (by decide : (6 : ℕ) ≠ 0),sub_zero,add_zero,one_pow,mul_one]

private theorem flat_below (ι : K) (t : NormalIndex) {n : ℕ} (h : n < pivot t) :
    (flat ι (normal t)).coeff n = 0 := by
  rw [flat_normal,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',
    if_neg (Nat.not_le.mpr h),mul_zero]

private theorem flat_at (ι : K) (t : NormalIndex) :
    (flat ι (normal t)).coeff (pivot t) = amp ι t := by
  rw [flat_normal,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',
    if_pos le_rfl,Nat.sub_self,tail_const,mul_one]

private theorem pivot_inj {a b : NormalIndex} (hw : weight a = weight b)
    (hp : pivot a = pivot b) : a=b := by
  rcases a with ⟨e,j,k⟩
  rcases b with ⟨f,l,m⟩
  cases e <;> cases f <;>
    simp only [weight,pivot,Bool.toNat,Bool.cond_true,Bool.cond_false] at hw hp
  · have hj : j=l := by omega
    have hk : k=m := by omega
    simp [hj,hk]
  · omega
  · omega
  · have hj : j=l := by omega
    have hk : k=m := by omega
    simp [hj,hk]

variable [CharZero K]

private theorem amp_ne (ι : K) (hi : ι^2 = -1) (t : NormalIndex) : amp ι t ≠ 0 := by
  have hι : ι ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hi
    exact (neg_ne_zero.mpr one_ne_zero) hi.symm
  have h2 : ((2:K)⁻¹) ≠ 0 := inv_ne_zero (by norm_num)
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ (mul_ne_zero h2 hι))

private theorem triangular (ι : K) (hi : ι^2 = -1) (s : Finset NormalIndex) (d : ℕ)
    (a : NormalIndex → K) (grade : ∀ t ∈ s, weight t=d)
    (zeroFlat : ∑ t ∈ s, Polynomial.C (a t) * flat ι (normal t) = 0) :
    ∀ t ∈ s, a t=0 := by
  classical
  intro t ht
  by_contra ht0
  let live := s.filter fun j => a j ≠ 0
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image live pivot
    ⟨t,Finset.mem_filter.mpr ⟨ht,ht0⟩⟩
  have hm' : m ∈ s ∧ a m ≠ 0 := Finset.mem_filter.mp hm
  have read : (∑ j ∈ s, (Polynomial.C (a j) * flat ι (normal j)).coeff (pivot m)) = 0 := by
    simpa only [Polynomial.finset_sum_coeff,Polynomial.coeff_zero] using
      congrArg (fun p : Polynomial K => p.coeff (pivot m)) zeroFlat
  rw [Finset.sum_eq_single m] at read
  · rw [Polynomial.coeff_C_mul,flat_at] at read
    exact (mul_ne_zero hm'.2 (amp_ne ι hi m)) read
  · intro j hj hjm
    rw [Polynomial.coeff_C_mul]
    by_cases h : a j=0
    · rw [h,zero_mul]
    · have hmj : pivot m ≤ pivot j := hmin j (Finset.mem_filter.mpr ⟨hj,h⟩)
      have ne : pivot m ≠ pivot j := fun eq =>
        hjm (pivot_inj ((grade m hm'.1).trans (grade j hj).symm) eq).symm
      rw [flat_below ι j (lt_of_le_of_ne hmj ne),mul_zero]
  · intro h
    exact (h hm'.1).elim

/-- No nonzero finite homogeneous normal word dies in the literal cover
map. This is a kernel assertion on normal forms, not arbitrary completed
series, and does not assume a fixed-ring comparison isomorphism. -/
theorem flat_normal_kernel (ι : K) (hi : ι^2 = -1) (s : Finset NormalIndex) (d : ℕ)
    (a : NormalIndex → K) (grade : ∀ t ∈ s, weight t=d)
    (zeroCover : onCentral ι hi
      (Ideal.Quotient.mkₐ K (Ideal.span { (Surface.surf : Ring3 K) })
        (psPoly (∑ t ∈ s, MvPolynomial.C (a t) * normal t))) = 0) :
    ∀ t ∈ s, a t=0 := by
  let p : MvPolynomial Axis K := ∑ t ∈ s, MvPolynomial.C (a t) * normal t
  change ambient ι (psPoly p) = 0 at zeroCover
  have hs := AlgHom.congr_fun (poly_map ι) p
  change ambient ι (psPoly p) = psPoly (polyEval ι p) at hs
  have hz : polyEval ι p = 0 := (MvPolynomial.coe_eq_zero_iff).mp (hs.symm.trans zeroCover)
  have hf : flat ι p=0 := by rw [flat,AlgHom.comp_apply,hz,map_zero]
  apply triangular ι hi s d a grade
  simpa only [p,map_sum,map_mul,flat_C] using hf

#print axioms flat_normal_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.PolynomialKernel
end
