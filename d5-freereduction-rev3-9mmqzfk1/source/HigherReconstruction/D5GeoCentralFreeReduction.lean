import HigherReconstruction.GTActual
import HigherReconstruction.GLTriple
import HigherReconstruction.PeifferCorner
import Mathlib.LinearAlgebra.Pi

/-!
# Free summands in the actual surface factorization lift

The row of the actual surface MF extends along that same dual slice.
Lift its finitely many coefficients and use the two literal d₀
squares. A free surface summand would give a genuine free summand
upstairs, not just an isomorphism in a stable category.
-/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction

open Edge Disk GenericDoubleRoot Singular Affine
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open Chart
open scoped BigOperators
attribute [local instance] Disk.Ordered.scalars local_ring noeth Fibre.MF.scalars
universe u
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 600000

private theorem row_sum {A : Type u} [CommRing A] {n : ℕ}
    (f : (Fin n → A) →ₗ[A] A) (x : Fin n → A) :
    f x = ∑ j, x j * f (Pi.single j (1 : A)) := by
  let e : Fin n → (Fin n → A) := fun j => Pi.single j (1 : A)
  have single_s (j : Fin n) :
      (x j) • (e j : Fin n → A) = (Pi.single j (x j) : Fin n → A) := by
    change (x j) • (Pi.single j (1:A) : Fin n → A) = _
    rw [← Pi.single_smul' j (x j) (1:A),smul_eq_mul,mul_one]
  calc
    f x = f (∑ j : Fin n, (x j) • (e j : Fin n → A)) := by
      apply congrArg f
      simp only [single_s,LinearMap.sum_single_apply]
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,e]

variable {K : Type u} [Field K] [CharZero K] {c : K}
  {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
  [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
  (U : Model c M) (q : U.actualCut)

local notation "R" => Local.BaseRing c
local notation "Z" => centralRing K

private theorem reduce_coordinates {n : ℕ} (a : Fin n → S K) :
    (fun j => overRing c ((equation c).reduced n a j)) =
      (Fibre.hyp (Surface.surf : Ring3 K) (surf_regular K)).reduced n
        ((Fibre.actual K).onFree n a) := by
  funext j
  change overRing c (Fibre.Disk.project K (H_c c) (a j)) =
    Fibre.Disk.project K (Surface.surf : Ring3 K) ((Fibre.actual K).φ (a j))
  exact (Fibre.actual K).onRing_mk (Fibre.specialise c) (a j)

private theorem same_dual_insertion (x : M) :
    (fun j => overRing c (U.frame.dual.j x j)) =
      U.zeroFrame.dual.j (U.over q x) := by
  obtain ⟨v,rfl⟩ := U.e.onto x
  have a := U.frame.dual.jp v
  change U.frame.dual.j (U.e.p v) = (equation c).reduced U.m (U.mf.d₀ v) at a
  have b : U.over q (U.e.p v) =
      U.zeroFrame.e.p ((Fibre.actual K).onFree U.n v) := q.square v
  have d := U.zeroFrame.dual.jp ((Fibre.actual K).onFree U.n v)
  change U.zeroFrame.dual.j
      (U.zeroFrame.e.p ((Fibre.actual K).onFree U.n v)) =
    (Fibre.hyp (Surface.surf : Ring3 K) (surf_regular K)).reduced U.m
      (U.surface.d₀ ((Fibre.actual K).onFree U.n v)) at d
  rw [a,b,d,U.reduce₀]
  exact reduce_coordinates (c:=c) (U.mf.d₀ v)

theorem lift_surface_row (p : U.surface.Coker →ₗ[Z] Z) :
    ∃ f : M →ₗ[R] R, ∀ x : M, overRing c (f x) = p (U.over q x) := by
  obtain ⟨row,hrow⟩ := U.zeroFrame.dual.dual_right p
  change ∀ y, row (U.zeroFrame.dual.j y) = p y at hrow
  choose a ha using fun i : Fin U.m =>
    ring_onto c (row (Pi.single i (1 : Z)))
  let f : (Fin U.m → R) →ₗ[R] R :=
    ∑ j, (a j) • (LinearMap.proj j)
  have reads (w : Fin U.m → R) :
      overRing c (f w) = row (fun j => overRing c (w j)) := by
    calc
      overRing c (f w) = ∑ j, overRing c (a j) * overRing c (w j) := by
        simp only [f,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
          smul_eq_mul,map_sum,map_mul]
      _ = row (fun j => overRing c (w j)) := by
        rw [row_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [ha,mul_comm]
  refine ⟨f.comp U.frame.dual.j,fun x => ?_⟩
  change overRing c (f (U.frame.dual.j x)) = p (U.over q x)
  rw [reads,same_dual_insertion U q,hrow]

include q in
theorem surface_free_lifts (a : Corner Z U.surface.Coker) :
    Nonempty (Corner R M) := by
  obtain ⟨f,hf⟩ := lift_surface_row U q a.p
  obtain ⟨x,hx⟩ := U.over_onto q (a.j 1)
  have hx' : overRing c (f x) = 1 := by rw [hf,hx,a.split]
  have ht : Local.time c ∈ IsLocalRing.maximalIdeal R :=
    Local.in_maximal c _ List.mem_cons_self
  have hz : overRing c (f x - 1) = 0 := by rw [map_sub,hx',map_one,sub_self]
  obtain ⟨b,hb⟩ := (ring_kernel (c:=c) (f x - 1)).mp hz
  have hmem : f x - 1 ∈ IsLocalRing.maximalIdeal R := by
    rw [← hb,mul_comm]
    exact (IsLocalRing.maximalIdeal R).mul_mem_left b ht
  have hunit : IsUnit (f x) := (IsLocalRing.notMem_maximalIdeal).mp (by
    intro bad
    have bad1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have k := (IsLocalRing.maximalIdeal R).sub_mem bad hmem
      simpa only [sub_sub_cancel] using k
    exact ((IsLocalRing.mem_maximalIdeal (1 : R)).mp bad1) isUnit_one)
  obtain ⟨v,hv⟩ := hunit
  let y : M := (↑(v⁻¹) : R) • x
  have hy : f y = 1 := by
    calc
      f y = (↑(v⁻¹) : R) • f x := map_smul f _ _
      _ = (↑(v⁻¹) : R) * (v : R) := by rw [← hv,smul_eq_mul]
      _ = 1 := by simp
  refine ⟨⟨f,(LinearMap.id : R →ₗ[R] R).smulRight y,fun a => ?_⟩⟩
  change f (a • y) = a
  rw [map_smul,hy,smul_eq_mul,mul_one]

include q in
theorem surface_no_free (h : IsEmpty (Corner R M)) :
    IsEmpty (Corner Z U.surface.Coker) :=
  ⟨fun a => (surface_free_lifts U q a).elim h.false⟩

#print axioms lift_surface_row
#print axioms surface_free_lifts
#print axioms surface_no_free

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
end
