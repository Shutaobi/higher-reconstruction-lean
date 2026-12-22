import HigherReconstruction.PeifferNoSummand
import HigherReconstruction.PeifferRegularNakayama
import HigherReconstruction.HJFinite

/-!
# §7.4 triangular unit test at the actual unlocalized tilting endomorphism
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
open FiniteQuotient FiniteQuotient.Standard IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 85000
variable {R M : Type u} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
local notation "Λ" => Module.End R (R × M)
local notation "𝔪" => maximalIdeal R
local notation "ϵ" => ((1:R),(0:M))

variable {k : Type u} [Field k] [Algebra k R] [Module k M] [IsScalarTower k R M]
    (nf : IsEmpty (Corner R M)) (res : Function.Surjective (algebraMap k (R ⧸ 𝔪)))

include nf in
/-- Every endomorphism killed by the h-adjoined quotient sends a
pure M vector into 𝔪 times *both* output summands. The same estimate
works after applying the cokernel projection used below. -/
theorem lower_shadow {W : Type u} [AddCommGroup W] [Module R W]
    (q : (R × M) →ₗ[R] W) (z : Λ) (hz : (C R M).read k z = 0) (v : M) :
    q (z (0,v)) ∈ 𝔪 • (⊤ : Submodule R W) := by
  refine ((C R M).laws k).sums
    (fun a => q (a (0,v)) ∈ 𝔪 • (⊤ : Submodule R W)) ?_ ?_ ?_ z hz
  · change q 0 ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro a b
    let f := (LinearMap.fst R R M).comp (b.comp (LinearMap.inr R R M))
    change q (a (f v,0)) ∈ _
    have e : (f v,(0:M)) = f v • ϵ :=
      Prod.ext (mul_one _).symm (smul_zero _).symm
    rw [e,map_smul,map_smul]
    exact Submodule.smul_mem_smul (functional nf f v) Submodule.mem_top
  · intro a b ha hb
    change q (a (0,v) + b (0,v)) ∈ _
    rw [map_add]
    exact Submodule.add_mem _ ha hb

include nf in
/-- Nakayama on coker(x). We can clear the R coordinate using x(1,0)
because it has a unit upper entry. A *one-sided* inverse in the stable
quotient is enough to lift the remaining column modulo 𝔪. -/
theorem unit_of_right [IsNoetherianRing R] [Module.Finite R M] (x y : Λ)
    (u : IsUnit (x ϵ).1) (hy : (C R M).read k (x*y) = 1) : IsUnit x := by
  letI : Module.Finite R (R × M) := D5Contact.Formal.Geometry.Fibre.McKay.finite_pair
  let U := LinearMap.range x
  let q := U.mkQ
  have qx (v : R × M) : q (x v) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,rfl⟩
  have small (v : M) : q (0,v) ∈ 𝔪 • (⊤ : Submodule R ((R × M) ⧸ U)) := by
    have z : (C R M).read k (1 - x*y) = 0 := by rw [map_sub,map_one,hy,sub_self]
    have a := lower_shadow nf q _ z v
    change q ((0,v)-x (y (0,v))) ∈ _ at a
    rwa [map_sub,qx,sub_zero] at a
  have all : (⊤ : Submodule R ((R × M) ⧸ U)) = ⊥ := by
    apply Module.Finite.fg_top.eq_bot_of_le_jacobson_smul
    rw [←Ideal.jacobson_bot,jacobson_eq_maximalIdeal _ bot_ne_top]
    intro w _
    obtain ⟨v,rfl⟩ := (show Function.Surjective q from U.mkQ_surjective) w
    obtain ⟨b,hb⟩ := u.exists_left_inv
    let r := v.1 * b
    have key : (v - x (r • ϵ)).1 = 0 := by
      rw [map_smul]
      change v.1 - v.1 * b * (x ϵ).1 = 0
      rw [mul_assoc,hb,mul_one,sub_self]
    have e : q (0,(v - x (r • ϵ)).2) = q v := by
      have w : ((0:R),(v - x (r • ϵ)).2) = v - x (r • ϵ) := Prod.ext key.symm rfl
      rw [w,map_sub,qx,sub_zero]
    rw [←e]
    exact small _
  have onto : Function.Surjective x := by
    intro v
    have z : q v ∈ (⊥ : Submodule R ((R × M) ⧸ U)) := by rw [←all];trivial
    exact (Submodule.Quotient.mk_eq_zero _).mp ((Submodule.mem_bot R).mp z)
  exact (Module.End.isUnit_iff x).mpr
    ⟨IsNoetherian.injective_of_surjective_endomorphism x onto,onto⟩

include nf in
theorem lift_unit [IsNoetherianRing R] [Module.Finite R M] (x : Λ)
    (u : IsUnit (x ϵ).1) (h : IsUnit ((C R M).read k x)) : IsUnit x := by
  obtain ⟨w,hw⟩ := h.exists_right_inv
  obtain ⟨y,rfl⟩ := ((C R M).laws k).onto w
  exact unit_of_right nf x y u (by rw [map_mul,hw])

#print axioms lower_shadow
#print axioms unit_of_right
#print axioms lift_unit
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks

