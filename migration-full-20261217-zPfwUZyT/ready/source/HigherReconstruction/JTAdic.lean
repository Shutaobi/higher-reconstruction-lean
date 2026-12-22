import HigherReconstruction.JTTests
import HigherReconstruction.PCFinished
import HigherReconstruction.PDCorner

/-!
# The adic and weak topologies give cofinal tests

Only a coordinate homeomorphism on the coefficient space is used here.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Joint
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.PCTensor.Bar
variable {R : Type u} [CommRing R] [Algebra k R] {I : Ideal R}
  {A B : Type u} [AddCommGroup A] [Module k A] [Module R A] [IsScalarTower k R A]
  [AddCommGroup B] [Module k B] [Module R B] [IsScalarTower k R B]



theorem adic_tests (E : A ≃ₗ[k] Dual k V)
    (he : @Continuous _ _ (adicBasis I A).topology (weak k V) E)
    (hr : @Continuous _ _ (weak k V) (adicBasis I A).topology E.symm) :
    Tests (moduleMk k R A I) E.toLinearMap := by
  rw [module_topology k R A I] at he hr
  constructor
  · exact moduleMk_surj k R A I
  · intro i j hij a b e
    exact congrArg (moduleDown k R A I hij) e
  · exact fun l _ => ⟨E.symm l,fun v _ => LinearMap.congr_fun (E.apply_symm_apply l) v⟩
  · intro v
    letI := (moduleChart k R A I).basis.topology
    letI := weak k V
    letI : TopologicalSpace k := ⊥
    letI : DiscreteTopology k := discreteTopology_bot _
    have ho := (isOpen_discrete ({0} : Set k)).preimage ((eval_continuous v).comp he)
    obtain ⟨n,hn⟩ := ho 0 (by change E 0 v=0;rw [map_zero];rfl)
    refine ⟨n,?_⟩
    intro a b hab
    have hz : E (a-b) v=0 := hn (a-b) (by
      change moduleMk k R A I n (a-b-0)=0
      rw [sub_zero,map_sub,hab,sub_self])
    rw [map_sub,LinearMap.sub_apply] at hz
    exact sub_eq_zero.mp hz
  · intro n
    let U := (moduleChart k R A I).basis.atLevel n
    have ho := ((moduleChart k R A I).basis.open_iff U).mpr ⟨n,le_rfl⟩
    letI := weak k V
    letI := (moduleChart k R A I).basis.topology
    have hp := ho.preimage hr
    rw [← finite_eq] at hp
    obtain ⟨t,ht⟩ := hp 0 (by change E.symm 0 ∈ U;rw [map_zero];exact U.zero_mem)
    refine ⟨t,?_⟩
    intro a b hab
    have hz : E.symm (E (a-b)) ∈ U := ht _ (by
      intro v hv
      rw [map_sub,LinearMap.sub_apply,show E a v=E b v from hab v hv,sub_self];rfl)
    rw [E.symm_apply_apply] at hz
    change moduleMk k R A I n (a-b)=0 at hz
    rwa [map_sub,sub_eq_zero] at hz

theorem ring_to_module (k : Type u) [Field k] [Algebra k R]
    (I : Ideal R) (n : ℕ) {a b : R} (h : ringMk k R I n a = ringMk k R I n b) :
    moduleMk k R R I n a = moduleMk k R R I n b := by
  have hz : ringMk k R I n (a-b) = 0 := by rw [map_sub,h,sub_self]
  have hm : a-b ∈ I^n := (Ideal.Quotient.eq_zero_iff_mem).mp hz
  rw [← sub_eq_zero,← map_sub]
  change (Submodule.Quotient.mk (a-b) : ModuleQuot R R I n) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  have hu : (a-b) • (1:R) ∈ ModulePower R R I n :=
    Submodule.smul_mem_smul hm Submodule.mem_top
  rwa [smul_eq_mul,mul_one] at hu

theorem Tests.ring {f : R →ₗ[k] Dual k V} (h : Tests (moduleMk k R R I) f) :
    Tests (fun n => (ringMk k R I n).toLinearMap) f where
  onto := ringMk_surj k R I
  lower i j hij a b he := ring_congr k I i (h.lower i j hij a b (ring_to_module k I j he))
  dense := h.dense
  read := by
    intro v
    obtain ⟨n,hn⟩ := h.read v
    exact ⟨n,fun a b he => hn a b (ring_to_module k I n he)⟩
  see := by
    intro n
    obtain ⟨t,ht⟩ := h.see n
    exact ⟨t,fun a b he => ring_congr k I n (ht a b he)⟩

#print axioms adic_tests
#print axioms Tests.ring
end Joint
end HigherReconstruction.PCDual
