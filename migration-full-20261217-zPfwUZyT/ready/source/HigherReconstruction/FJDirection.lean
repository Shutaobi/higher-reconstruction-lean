import HigherReconstruction.FIChoice

/-!
# A residue functional separating the chosen cotangent direction
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


namespace Depth
variable [IsLocalRing S] {x : S}

theorem separate (hx : x ∈ maximalIdeal S) (h : x ∉ maximalIdeal S * maximalIdeal S) :
    ∃ v : maximalIdeal S →ₗ[S] (S ⧸ maximalIdeal S), v ⟨x,hx⟩ = 1 ∧
      ∀ z : maximalIdeal S, v (x • z) = 0 := by
  let m := maximalIdeal S
  let u : m := ⟨x,hx⟩
  have hn : close S m u ≠ 0 := by
    intro he
    apply h
    have hu : u ∈ mf S m := (Submodule.Quotient.mk_eq_zero _).mp he
    exact Submodule.smul_induction_on (p:=fun z : m => z.val ∈ m*m) hu
      (fun _ hr z _ => Ideal.mul_mem_mul hr z.property)
      (fun _ _ hy hz => (m*m).add_mem hy hz)
  let k := S ⧸ m
  letI := Ideal.Quotient.field m
  let f := LinearMap.toSpanSingleton k (fibre S m) (close S m u)
  obtain ⟨l,hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton _ _ hn)
  let v := (l.restrictScalars S).comp (close S m)
  refine ⟨v,?_,fun z => ?_⟩
  · have he : l ((1 : k) • close S m u) = 1 := LinearMap.congr_fun hl (1 : k)
    rw [one_smul] at he
    exact he
  · rw [map_smul,←IsScalarTower.algebraMap_smul (S ⧸ m),
      show algebraMap S (S ⧸ m) x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,zero_smul]

#print axioms separate
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

