import HigherReconstruction.FixedPhiDual
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The residue pairing of the one-parameter lattice

Set O = k[[t]], L = O[t⁻¹]. The principal-parts quotient is the actual
module quotient L/O, not a presumed coordinate space. The residue
map is built from finite-denominator representatives in Localization.Away.
-/

noncomputable section
namespace HigherReconstruction.ResidueDual

open PowerSeries
open scoped BigOperators

abbrev O (k : Type*) [Field k] := PowerSeries k
abbrev L (k : Type*) [Field k] := Localization.Away (PowerSeries.X : O k)

variable {k : Type*} [Field k]

def denom (n : ℕ) : Submonoid.powers (PowerSeries.X : O k) :=
  ⟨PowerSeries.X^n, ⟨n,rfl⟩⟩

def frac (a : O k) (n : ℕ) : L k :=
  IsLocalization.mk' _ a (denom n)

theorem map_inj : Function.Injective (algebraMap (O k) (L k)) :=
  IsLocalization.injective _ (by
    intro a ha
    obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff a PowerSeries.X).mp ha
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n PowerSeries.X_ne_zero))

theorem frac_eq_iff (a b : O k) (n m : ℕ) :
    frac a n = frac b m ↔ a * PowerSeries.X^m = b * PowerSeries.X^n := by
  rw [frac,frac,IsLocalization.mk'_eq_iff_eq]
  exact map_inj.eq_iff.trans (by
    change PowerSeries.X^m * a = PowerSeries.X^n * b ↔ _
    rw [mul_comm (PowerSeries.X^m) a, mul_comm (PowerSeries.X^n) b])

theorem frac_repr (x : L k) : ∃ n a, frac a n = x := by
  obtain ⟨⟨a,s⟩,h⟩ := IsLocalization.surj (Submonoid.powers (PowerSeries.X : O k)) x
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff s.val PowerSeries.X).mp s.property
  refine ⟨n,a,IsLocalization.mk'_eq_iff_eq_mul.mpr ?_⟩
  change (algebraMap (O k) (L k)) a = x * (algebraMap (O k) (L k)) (PowerSeries.X^n)
  rw [hn]
  exact h.symm

theorem frac_add (a b : O k) (n m : ℕ) :
    frac a n + frac b m = frac (a*PowerSeries.X^m + b*PowerSeries.X^n) (n+m) := by
  have h := IsLocalization.mk'_add (S := L k) a b (denom n) (denom m)
  have hd : denom (k := k) n * denom m = denom (n+m) :=
    Subtype.ext (pow_add PowerSeries.X n m).symm
  rw [hd] at h
  exact h.symm

theorem frac_of_series (a : O k) : frac a 0 = algebraMap (O k) (L k) a := by
  have h : denom (k := k) 0 = 1 := Subtype.ext (pow_zero _)
  rw [frac,h,IsLocalization.mk'_one]

theorem frac_mul_series (a b : O k) (n : ℕ) :
    a • frac b n = frac (a*b) n := by
  rw [Algebra.smul_def, frac, frac, IsLocalization.mul_mk'_eq_mk'_of_mul]

theorem frac_smul (c : k) (a : O k) (n : ℕ) :
    c • frac a n = frac (c•a) n := by
  have hh : c • a = (algebraMap k (O k) c)*a := Algebra.smul_def c a
  rw [hh, ← frac_mul_series, algebraMap_smul]

end HigherReconstruction.ResidueDual
end

noncomputable section
namespace HigherReconstruction.ResidueDual

open PowerSeries
open scoped BigOperators

variable {k : Type*} [Field k]


def numeratorResidue (n : ℕ) : O k →ₗ[k] k :=
  match n with
  | 0 => 0
  | m+1 => PowerSeries.coeff m

theorem res_shift (p : O k) (n m : ℕ) :
    numeratorResidue (n+m) (p * PowerSeries.X^m) = numeratorResidue n p := by
  cases n with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [Nat.zero_add]
      change PowerSeries.coeff m (p * PowerSeries.X^(m+1)) = 0
      rw [PowerSeries.coeff_mul_X_pow',if_neg (by omega)]
  | succ n =>
    have h : n+1+m=(n+m)+1 := by omega
    rw [h]
    exact PowerSeries.coeff_mul_X_pow p m n

theorem res_independent {a b : O k} {n m : ℕ} (h : frac a n = frac b m) :
    numeratorResidue n a = numeratorResidue m b := by
  calc
    _ = numeratorResidue (n+m) (a * PowerSeries.X^m) := (res_shift _ _ _).symm
    _ = numeratorResidue (m+n) (b * PowerSeries.X^n) := by
      rw [(frac_eq_iff _ _ _ _).mp h, Nat.add_comm n m]
    _ = _ := res_shift _ _ _

private def resFun (x : L k) : k :=
  numeratorResidue (Classical.choose (frac_repr x))
    (Classical.choose (Classical.choose_spec (frac_repr x)))

private theorem resFun_frac (p : O k) (n : ℕ) :
    resFun (frac p n) = numeratorResidue n p :=
  res_independent (Classical.choose_spec (Classical.choose_spec (frac_repr (frac p n))))

/-- The actual coefficient of t⁻¹, defined independently of the
denominator of the power-series fraction. -/
def localResidue : L k →ₗ[k] k where
  toFun := resFun
  map_add' x y := by
    obtain ⟨n,a,rfl⟩ := frac_repr x
    obtain ⟨m,b,rfl⟩ := frac_repr y
    rw [frac_add,resFun_frac,map_add,res_shift, Nat.add_comm n m,res_shift,
      resFun_frac,resFun_frac]
  map_smul' c x := by
    obtain ⟨n,a,rfl⟩ := frac_repr x
    rw [frac_smul,resFun_frac,map_smul,resFun_frac,RingHom.id_apply]

theorem localResidue_frac (p : O k) (n : ℕ) :
    (localResidue (k := k)) (frac p n) = numeratorResidue n p := resFun_frac p n

def regular (k : Type*) [Field k] : Submodule (O k) (L k) :=
  LinearMap.range (Algebra.linearMap (O k) (L k))

/-- Principal parts L/O with their genuine scalar action of O. -/
abbrev P (k : Type*) [Field k] := L k ⧸ regular k

def part : L k →ₗ[O k] P k := (regular k).mkQ

theorem part_of_series (a : O k) : (part (k := k)) (algebraMap (O k) (L k) a) = 0 :=
  (Submodule.Quotient.mk_eq_zero (regular k)).mpr ⟨a,rfl⟩

def residue : P k →ₗ[k] k :=
  ((regular k).restrictScalars k).liftQ (localResidue (k := k)) (by
    rintro _ ⟨a,rfl⟩
    change (localResidue (k := k)) (algebraMap (O k) (L k) a) = 0
    rw [← frac_of_series,localResidue_frac]
    rfl)

theorem residue_part (x : L k) : (residue (k := k)) ((part (k := k)) x) = (localResidue (k := k)) x := rfl

def negativePower (n : ℕ) : P k := (part (k := k)) (frac 1 (n+1))

theorem residue_negativePower (a : O k) (n : ℕ) :
    (residue (k := k)) (a • (negativePower (k := k)) n) = PowerSeries.coeff n a := by
  change (residue (k := k)) (a • (part (k := k)) (frac 1 (n+1))) = _
  rw [← map_smul (part (k := k)), frac_mul_series, mul_one,residue_part,localResidue_frac]
  rfl

end HigherReconstruction.ResidueDual
end

noncomputable section
namespace HigherReconstruction.ResidueDual

open PowerSeries
open scoped BigOperators

variable {k : Type*} [Field k]


theorem frac_shift (a : O k) (n m : ℕ) :
    frac (a*PowerSeries.X^m) (n+m) = frac a n := by
  rw [frac_eq_iff, pow_add]
  ac_rfl

theorem frac_add_same (a b : O k) (n : ℕ) :
    frac (a+b) n = frac a n + frac b n := by
  rw [frac_add, ← add_mul, frac_shift]

def tail (a : O k) : O k := PowerSeries.mk fun n => PowerSeries.coeff (n+1) a

theorem split_series (a : O k) :
    a = PowerSeries.C (PowerSeries.coeff 0 a) + tail a * PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rw [map_add, ← pow_one (PowerSeries.X : O k), PowerSeries.coeff_mul_X_pow']
  cases n with
  | zero => simp
  | succ m => simp [tail]

theorem part_recur (a : O k) (n : ℕ) :
    (part (k := k)) (frac a (n+1)) = PowerSeries.coeff 0 a • (negativePower (k := k)) n + (part (k := k)) (frac (tail a) n) := by
  let c := PowerSeries.coeff 0 a
  have hpow : frac (tail a * PowerSeries.X) (n+1) = frac (tail a) n := by
    rw [← pow_one (PowerSeries.X : O k), frac_shift]
  have h₀ : frac (PowerSeries.C c) (n+1) = c • frac (1 : O k) (n+1) := by
    rw [frac_smul, PowerSeries.smul_eq_C_mul, mul_one]
  have he : frac a (n+1) = frac (PowerSeries.C c) (n+1) + frac (tail a * PowerSeries.X) (n+1) :=
    (congrArg (fun p => frac p (n+1)) (split_series a)).trans (frac_add_same _ _ _)
  change (part (k := k)) (frac a (n+1)) = c • (part (k := k)) (frac 1 (n+1)) + (part (k := k)) (frac (tail a) n)
  rw [he,hpow,h₀,map_add, ← LinearMap.restrictScalars_apply k (part (k := k)), map_smul]
  rfl

theorem negativePower_spans :
    Submodule.span k (Set.range (negativePower (k := k))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨p,rfl⟩ := (regular k).mkQ_surjective z
  obtain ⟨n,a,rfl⟩ := frac_repr p
  change (part (k := k)) (frac a n) ∈ Submodule.span k (Set.range (negativePower (k := k)))
  induction n generalizing a with
  | zero => rw [frac_of_series,part_of_series]; exact Submodule.zero_mem _
  | succ n ih =>
    rw [part_recur]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨n,rfl⟩)) (ih (tail a))

def pairing : O k →ₗ[k] (P k →ₗ[k] k) :=
  LinearMap.mk₂ k (fun a u => (residue (k := k)) (a • u))
    (by intro a b u; dsimp only; rw [add_smul,map_add])
    (by intro c a u; dsimp only; rw [smul_assoc,map_smul])
    (by intro a u v; dsimp only; rw [smul_add,map_add])
    (by intro c a u; dsimp only; rw [smul_comm a c u,map_smul])

theorem pairing_apply (a : O k) (u : P k) : (pairing (k := k)) a u = (residue (k := k)) (a • u) := rfl

theorem pairing_bijective : Function.Bijective (pairing (k := k)) := by
  constructor
  · intro a b h
    apply PowerSeries.ext
    intro n
    simpa only [pairing_apply, residue_negativePower] using
      LinearMap.congr_fun h ((negativePower (k := k)) n)
  · intro f
    let a : O k := PowerSeries.mk (fun n => f ((negativePower (k := k)) n))
    refine ⟨a, LinearMap.ext ?_⟩
    intro z
    have hz : z ∈ Submodule.span k (Set.range (negativePower (k := k))) := by
      rw [negativePower_spans]
      exact Submodule.mem_top
    refine Submodule.span_induction (p := fun t _ => (pairing (k := k)) a t = f t)
      ?_ (by simp) ?_ ?_ hz
    · rintro _ ⟨n,rfl⟩
      rw [pairing_apply,residue_negativePower,PowerSeries.coeff_mk]
    · intro u v _ _ hu hv
      rw [map_add,map_add,hu,hv]
    · intro c u _ hu
      rw [map_smul,map_smul,hu]

/-- Full algebraic dual, not the restricted dual of finite support. The
series corresponding to f has n-th coefficient f([t⁻ⁿ⁻¹]). -/
def residueEquiv : O k ≃ₗ[k] (P k →ₗ[k] k) :=
  LinearEquiv.ofBijective (pairing (k := k)) pairing_bijective

theorem residueEquiv_apply (a : O k) (u : P k) :
    (residueEquiv (k := k)) a u = (residue (k := k)) (a • u) := rfl

theorem residueEquiv_symm_coeff (f : P k →ₗ[k] k) (n : ℕ) :
    PowerSeries.coeff n ((residueEquiv (k := k)).symm f) = f ((negativePower (k := k)) n) := by
  rw [← residue_negativePower, ← residueEquiv_apply, LinearEquiv.apply_symm_apply]

theorem pairing_parameter (a b : O k) (u : P k) :
    (pairing (k := k)) (a*b) u = (pairing (k := k)) a (b • u) := by
  rw [pairing_apply,pairing_apply,mul_smul]

end HigherReconstruction.ResidueDual
end

#print axioms HigherReconstruction.ResidueDual.frac_eq_iff
#print axioms HigherReconstruction.ResidueDual.frac_repr
#print axioms HigherReconstruction.ResidueDual.res_independent
#print axioms HigherReconstruction.ResidueDual.localResidue
#print axioms HigherReconstruction.ResidueDual.residue
#print axioms HigherReconstruction.ResidueDual.residue_negativePower
#print axioms HigherReconstruction.ResidueDual.part_recur
#print axioms HigherReconstruction.ResidueDual.negativePower_spans
#print axioms HigherReconstruction.ResidueDual.residueEquiv
#print axioms HigherReconstruction.ResidueDual.residueEquiv_symm_coeff
#print axioms HigherReconstruction.ResidueDual.pairing_parameter
