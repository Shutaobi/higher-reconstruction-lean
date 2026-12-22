import HigherReconstruction.D5GeoRowRegular

/-!
Descent of the centre from the actual generic corner to the integral
one. A supported central element remains central after localization by
sandwiching its test argument before clearing denominators. No normality
oracle or torsion-free hypothesis on the whole algebra is used.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u

open ResidueDual ResidueDual.Series PowerSeries
variable {K R : Type u} [Field K] [Ring R] [Algebra (O K) R] {e : R}

open scoped TensorProduct

def CentralCorner {A : Type u} [Ring A] (u d : A) : Prop :=
  Supported u d ∧ ∀ v, Supported u v → d*v=v*d

def GenericallyScalar (K : Type u) [Field K] {R : Type u}
    [Ring R] [Algebra (O K) R] (e : R) : Prop :=
  ∀ d : Localized K R, CentralCorner (lattice (k:=K) e) d →
    ∃ c : L K, d = c ⊗ₜ[O K] e

namespace Row
variable (ρ : Row K e)

open Cube (denominators part_tmul part_lattice part_mul part_rep part_shift)


include ρ

theorem generic_centre {d : R} (hd : CentralCorner e d) :
    CentralCorner (lattice (k:=K) e) (lattice (k:=K) d) := by
  rw [← part_lattice,← part_lattice]
  refine ⟨⟨by rw [part_mul,hd.1.1],by rw [part_mul,hd.1.2]⟩,?_⟩
  intro v hv
  obtain ⟨n,a,rfl⟩ := part_rep v
  have hs : Supported e (e*a*e) :=
    ⟨by rw [← mul_assoc,← mul_assoc,ρ.idem],by rw [mul_assoc _ e e,ρ.idem]⟩
  have eq : Cube.part (K:=K) n (e*a*e) = Cube.part (K:=K) n a := by
    have h := congrArg (fun z => z * Cube.part (K:=K) 0 e) hv.1
    change Cube.part (K:=K) 0 e * Cube.part n a * Cube.part 0 e = Cube.part n a * Cube.part 0 e at h
    rw [hv.2,part_mul 0 n,part_mul,Nat.zero_add,Nat.add_zero] at h
    exact h
  rw [← eq,part_mul,part_mul,Nat.zero_add,Nat.add_zero,hd.2 _ hs]

variable [Algebra K R] [IsScalarTower K (O K) R] [Module.Finite K (R ⧸ atX K R)]
    (sep : Separated K R) (simple : GenericallyScalar K e)

include sep simple

theorem scalar {d : R} (hd : CentralCorner e d) : ∃ r : O K, d=r • e := by
  obtain ⟨l,hl⟩ := simple _ (ρ.generic_centre hd)
  obtain ⟨n,r,rfl⟩ := denominators l
  rw [part_tmul] at hl
  have eq : lattice (k:=K) ((X:O K)^(3*n) • d - r • e) = 0 := by
    rw [map_sub,map_smul,hl,← map_smul _ _ (r • e),← part_lattice,sub_eq_zero]
    simpa only [Nat.zero_add] using part_shift (K:=K) 0 n (r • e)
  have he := ρ.faith sep (a:=(X:O K)^(3*n) • d - r • e)
    (by rw [mul_sub,mul_smul_comm,mul_smul_comm,hd.1.1,ρ.idem]) eq
  exact ρ.clear sep (3*n) hd.1.1 r (sub_eq_zero.mp he)

theorem scalar_unit {d : R} (hd : CentralUnit e d) :
    ∃ r : (O K)ˣ, d=(r:O K) • e := by
  obtain ⟨r,hr⟩ := ρ.scalar sep simple ⟨hd.corner,hd.central⟩
  obtain ⟨u,rfl⟩ := ρ.unit_scalar sep d hd r hr
  exact ⟨u,hr⟩

theorem root_condition [CharZero K] (squares : ∀ x : K, ∃ y, y^2=x)
    {W : Type u} [Ring W] [Algebra K W] (Y : Fold K R W)
    (central : ∀ (r : O K) (v : W), Y.i (algebraMap (O K) R r)*v =
       v*Y.i (algebraMap (O K) R r)) : Y.RootCondition e := by
  intro d hd
  obtain ⟨u,hu⟩ := ρ.scalar_unit sep simple hd
  obtain ⟨v,hv⟩ := SeriesRoot.root squares (u⁻¹)
  refine ⟨Units.map (algebraMap (O K) R).toMonoidHom v,central v,?_⟩
  have h : (v:O K)*(v:O K) = (↑(u⁻¹):O K) := by
    rw [← hv,pow_two,Units.val_mul]
  rw [hu,pow_two]
  change ((u:O K) • e) * (algebraMap (O K) R v * algebraMap (O K) R v) = e
  rw [← map_mul,h,smul_mul_assoc,← Algebra.commutes,← Algebra.smul_def,← mul_smul,
    Units.mul_inv,one_smul]

end Row

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
