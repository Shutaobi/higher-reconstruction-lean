import HigherReconstruction.PeifferNoSummand

/-!
# §7.4 free-vertex character on the literal End(R ⊕ M)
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
    (nf : IsEmpty (Corner R M))

/-- The chosen residue field identification fixes every scalar. -/
def scalarEquiv (r : Function.Surjective (algebraMap k (R ⧸ 𝔪))) : k ≃ₐ[k] (R ⧸ 𝔪) := by
  refine AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ 𝔪)) ⟨?_,r⟩
  exact (algebraMap k (R ⧸ 𝔪)).injective

def point (r : Function.Surjective (algebraMap k (R ⧸ 𝔪))) : R →ₐ[k] k :=
  (scalarEquiv (k:=k) (R:=R) r).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k 𝔪)

theorem point_zero (hres : Function.Surjective (algebraMap k (R ⧸ 𝔪))) (x : R) : point (k:=k) (R:=R) hres x = 0 ↔ x ∈ 𝔪 := by
  let f := scalarEquiv (k:=k) (R:=R) hres
  change f.symm (Ideal.Quotient.mk 𝔪 x) = 0 ↔ _
  rw [map_eq_zero_iff f.symm f.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

include nf in
theorem upper (a : Λ) (v : M) : (a (0,v)).1 ∈ 𝔪 :=
  functional nf ((LinearMap.fst R R M).comp (a.comp (LinearMap.inr R R M))) v

omit [Module k M] [IsScalarTower k R M] in
include nf in
theorem read_left (hres : Function.Surjective (algebraMap k (R ⧸ 𝔪))) (a : Λ) (x : R × M) :
    point (k:=k) (R:=R) hres (a x).1 = point (k:=k) (R:=R) hres (a ϵ).1 * point (k:=k) (R:=R) hres x.1 := by
  have e : x = x.1 • ϵ + (0,x.2) := by
    refine Prod.ext ?_ ?_
    · exact ((congrArg (· + (0:R)) (mul_one x.1)).trans (add_zero _)).symm
    · exact ((congrArg (· + x.2) (smul_zero x.1)).trans (zero_add _)).symm
  have u : point (k:=k) (R:=R) hres (a (0,x.2)).1 = 0 := (point_zero (k:=k) (R:=R) hres _).mpr (upper nf a _)
  conv => lhs; rw [e,map_add,map_smul]
  change point (k:=k) (R:=R) hres (x.1 * (a ϵ).1 + (a (0,x.2)).1) = _
  rw [map_add,u,add_zero,map_mul,mul_comm]

/-- The possible off-diagonal product is killed by the no-free-line
condition. There is no ring homomorphism to the actual first block
before taking the residue. -/
def free (nf : IsEmpty (Corner R M)) (hres : Function.Surjective (algebraMap k (R ⧸ 𝔪))) :
    Λ →ₐ[k] k where
  toFun a := point (k:=k) (R:=R) hres (a ϵ).1
  map_zero' := map_zero _
  map_one' := map_one _
  map_add' a b := map_add _ _ _
  map_mul' a b := read_left (k:=k) nf hres a (b ϵ)
  commutes' c := by
    change point (k:=k) (R:=R) hres (c • (1:R)) = _
    rw [Algebra.smul_def,mul_one,(point (k:=k) (R:=R) hres).commutes]

theorem free_unit (hres : Function.Surjective (algebraMap k (R ⧸ 𝔪))) (x : Λ) : free (k:=k) nf hres x ≠ 0 ↔ IsUnit (x ϵ).1 := by
  change point (k:=k) (R:=R) hres (x ϵ).1 ≠ 0 ↔ _
  rw [Ne,point_zero]
  exact notMem_maximalIdeal

#print axioms scalarEquiv
#print axioms point
#print axioms point_zero
#print axioms upper
#print axioms read_left
#print axioms free
#print axioms free_unit
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks

