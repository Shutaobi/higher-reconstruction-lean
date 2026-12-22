import HigherReconstruction.PCQuotients
import HigherReconstruction.GZLiteralFiniteCut
import HigherReconstruction.HR67GZOriginalFullPathAugmentationPowers

/-! The topology of the augmentation powers is precisely the original
literal point topology. A point evaluation uses one length cutoff;
in the other direction a length cutoff uses finitely many actual paths. -/

noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedQuotient CompletedGinzburg PCTensor Literal
open scoped Classical

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

attribute [local instance] originalFullPathRingInst originalFullPathAlgebraInst

local notation "A" => OriginalFullPathRing k q
local notation "𝔞" => originalFullPathAugmentationIdeal (k:=k) q

def originalFullPathAugmentationBasis : PCTensor.Basis k A where
  atLevel n := (𝔞 ^ n).restrictScalars k
  anti := fun _ _ h _ hx => Ideal.pow_le_pow_right h hx

theorem originalFullPathAugmentationBasis_topology [Fintype I] [Fintype J] :
    (originalFullPathAugmentationBasis (k:=k) q).topology =
      (Literal.productTopology (k:=k) (q:=q) : TopologicalSpace A) := by
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := discreteTopology_bot _
  apply le_antisymm
  · intro s hs
    have hc : @Continuous A A (originalFullPathAugmentationBasis (k:=k) q).topology
        (Literal.productTopology (k:=k) (q:=q)) id := by
      apply continuous_point
      intro p
      rw [continuous_def]
      intro U _ x hx
      refine ⟨p.arrows.length+1, fun y hy => ?_⟩
      have hm : y - x ∈ 𝔞 ^ (p.arrows.length+1) := hy
      have hv : y p - x p = 0 :=
        ((originalFullPathAugmentationIdeal_pow_iff q (p.arrows.length+1) (y-x)).mp hm)
          p (Nat.lt_succ_self _)
      change y p ∈ U
      rw [sub_eq_zero.mp hv]
      exact hx
    exact (continuous_def.mp hc) s hs
  · intro s hs
    letI : TopologicalSpace A := Literal.productTopology (k:=k) (q:=q)
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨n, hn⟩ := hs x hx
    letI : Finite (Literal.Short q n) := finite_short q n
    let B (p : Literal.Short q n) : Set A := {y | y p.val = x p.val}
    have hb (p : Literal.Short q n) : IsOpen (B p) := by
      have hp : Continuous (fun y : A => y p.val) :=
        point_continuous (fun y : q.Path → k => fun t : q.Path => y t) p.val
      exact (isOpen_discrete {x p.val}).preimage hp
    refine ⟨⋂ p, B p, ?_, isOpen_iInter_of_finite hb, Set.mem_iInter.mpr fun _ => rfl⟩
    intro y hy
    apply hn
    change y - x ∈ 𝔞 ^ n
    apply (originalFullPathAugmentationIdeal_pow_iff q n (y-x)).mpr
    intro p hp
    exact sub_eq_zero.mpr (show y p = x p from Set.mem_iInter.mp hy ⟨p, hp.le⟩)

#print axioms originalFullPathAugmentationBasis
#print axioms originalFullPathAugmentationBasis_topology
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
