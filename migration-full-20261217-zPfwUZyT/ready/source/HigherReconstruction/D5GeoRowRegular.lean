import HigherReconstruction.D5GeoOddRoots
import HigherReconstruction.D5GeoFoldFrame
import HigherReconstruction.D5GeoClosedFibre

/-!
A single nonzero regular row is enough to descend corner scalars.
The ambient algebra may have t-torsion. We never cancel t there.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u

open ResidueDual ResidueDual.Series PowerSeries
variable {K R : Type u} [Field K] [Ring R] [Algebra (O K) R] {e : R}

structure Row (K : Type u) [Field K] {R : Type u} [Ring R] [Algebra (O K) R]
    (e : R) : Prop where
  idem : e*e=e
  nonzero : e ≠ 0
  regular : ∀ a : R, e*a=a → (X:O K) • a=0 → a=0

namespace Row
variable (ρ : Row K e)

include ρ

theorem cancel {a b : R} (ha : e*a=a) (hb : e*b=b)
    (eq : (X:O K) • a = (X:O K) • b) : a=b := by
  apply sub_eq_zero.mp
  apply ρ.regular
  · rw [mul_sub,ha,hb]
  · rw [smul_sub,eq,sub_self]

theorem cancel_pow (n : ℕ) (a : R) (ha : e*a=a) (eq : (X:O K)^n • a=0) : a=0 := by
  induction n with
  | zero => rwa [pow_zero,one_smul] at eq
  | succ n ih =>
    apply ih
    rw [pow_succ',mul_smul] at eq
    exact ρ.regular _ (by rw [mul_smul_comm,ha]) eq

theorem primitive (sep : Separated K R) : ¬ ∃ a : R, e = (X:O K) • a := by
  rintro ⟨a,ha⟩
  apply ρ.nonzero
  apply sep
  intro n
  induction n with
  | zero => exact ⟨e,by rw [pow_zero,one_smul]⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨b*a,by
      calc
        e = e*e := ρ.idem.symm
        _ = ((X:O K)^n • b)*((X:O K) • a) := congrArg₂ (· * ·) hb ha
        _ = _ := by rw [pow_succ,mul_smul,smul_mul_assoc,mul_smul_comm]⟩

theorem clear (sep : Separated K R) (n : ℕ) {a : R} (ha : e*a=a) (r : O K)
    (eq : (X:O K)^n • a = r • e) : ∃ y : O K, a=y • e := by
  induction n generalizing r with
  | zero => exact ⟨r,by rwa [pow_zero,one_smul] at eq⟩
  | succ n ih =>
    rw [pow_succ',mul_smul] at eq
    have hd : X ∣ r := by
      apply X_dvd_iff.mpr
      by_contra h
      have hu : IsUnit r := unit_of_nonzero r (by rwa [coeff_zero_eq_constantCoeff_apply])
      obtain ⟨u,rfl⟩ := hu
      apply ρ.primitive sep
      refine ⟨(↑(u⁻¹) : O K) • ((X:O K)^n • a),?_⟩
      rw [smul_comm (X:O K),eq,← mul_smul,Units.inv_mul,one_smul]
    obtain ⟨q,rfl⟩ := hd
    rw [mul_smul] at eq
    exact ih q (ρ.cancel (by rw [mul_smul_comm,ha]) (by rw [mul_smul_comm,ρ.idem]) eq)

theorem unit_scalar (sep : Separated K R) (d : R) (hd : CentralUnit e d)
    (a : O K) (eq : d=a • e) : IsUnit a := by
  apply unit_of_nonzero
  rw [coeff_zero_eq_constantCoeff_apply]
  intro h
  obtain ⟨z,_,hz,_⟩ := hd.inv
  obtain ⟨q,rfl⟩ := X_dvd_iff.mpr h
  apply ρ.primitive sep
  exact ⟨q • (e*z),by rw [← mul_smul,← smul_mul_assoc,← eq,hz]⟩

variable [Algebra K R] [IsScalarTower K (O K) R] [Module.Finite K (R ⧸ atX K R)]

theorem faith (sep : Separated K R) {a : R} (ha : e*a=a)
    (hz : lattice (k:=K) a = 0) : a=0 := by
  have h : lattice (k:=K) (Dual.quotient K R a) = 0 := by
    rw [← show _ = lattice (k:=K) (Dual.quotient K R a)
      from onLocalized_lattice (Dual.quotient K R).toLinearMap a,hz,map_zero]
  have hq : Dual.quotient K R a = 0 :=
    Parameter.lattice_injective (build sep).basis (h.trans (map_zero _).symm)
  obtain ⟨n,hn⟩ := (qzero a).mp hq
  exact ρ.cancel_pow n a ha hn

end Row

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
