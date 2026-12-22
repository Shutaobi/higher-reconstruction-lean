import HigherReconstruction.D5GeoMcKayWeights

/-! Use an actual opposite central fiber, preserving the original projector
readings. The output is first in the dual modules, and only a supplied
center-linear McKay dual identification allows reindexing. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open Edge Disk GenericDoubleRoot Singular Affine Cech
open MulOpposite
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars local_ring noeth Fibre.MF.scalars
universe u
variable {K : Type u} [Field K] [CharZero K] {c : K}
variable {Γ P Q L X : Type u} [Ring Γ] [Algebra (Local.BaseRing c) Γ]
  [Ring P] [Algebra (Local.BaseRing c) P]
  [AddCommGroup Q] [Module (Local.BaseRing c) Q] [AddCommGroup L] [Module (Local.BaseRing c) L]
  [AddCommGroup X] [Module (centralRing K) X] [Module.IsReflexive (centralRing K) X]
  [Algebra (Local.BaseRing c) (centralRing K)]
  (hf : algebraMap (Local.BaseRing c) (centralRing K) = (timeMap c).q)
  (i : Γ →ₐ[Local.BaseRing c] P) (d : P →ₗ[Local.BaseRing c] Q)
  (g : Q →ₗ[Local.BaseRing c] L)
  (v : Option V → Γ) (idem : ∀ j, v j * v j = v j)
  (A : V → Type u) [∀ j, AddCommGroup (A j)] [∀ j, Module (centralRing K) (A j)]
set_option maxRecDepth 8500
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 500000
local notation "S₀" => centralRing K

variable
    (iso : (centralRing K ⊗[Local.BaseRing c] Γ) ≃ₐ[centralRing K] (Module.End (centralRing K) X)ᵐᵒᵖ)
    (j₀ : centralRing K →ₗ[centralRing K] X) (p₀ : X →ₗ[centralRing K] centralRing K)
    (j : ∀ k, A k →ₗ[centralRing K] X) (p : ∀ k, X →ₗ[centralRing K] A k)
    (h₀ : p₀.comp j₀ = LinearMap.id) (h₁ : ∀ k, (p k).comp (j k) = LinearMap.id)
    (mark₀ : iso ((1 : centralRing K) ⊗ₜ[Local.BaseRing c] v none) = op (j₀.comp p₀))
    (mark₁ : ∀ k, iso ((1 : centralRing K) ⊗ₜ[Local.BaseRing c] v (some k)) = op ((j k).comp (p k)))
    (inj : Function.Injective i) (h : Function.Exact i.toLinearMap d) (e : Function.Exact d g)
    (r₀ : Time.Regular (Local.time c) Q) (r₁ : Time.Regular (Local.time c) L)

include hf idem h₀ h₁ mark₀ mark₁ inj h e r₀ r₁ in
theorem onColumns_of_opposite :
    OnColumns (c:=c) d (fun k => i (v k)) (fun k => Module.Dual S₀ (A k)) := by
  let l := Time.dualUnit (S:=S₀)
  let j₀' := p₀.dualMap.comp l.symm.toLinearMap
  let p₀' := l.toLinearMap.comp j₀.dualMap
  have h₀' : p₀'.comp j₀' = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change l (j₀.dualMap (p₀.dualMap (l.symm x))) = x
    have H := DFunLike.congr_fun (Time.dual_split j₀ p₀ h₀) (l.symm x)
    change j₀.dualMap (p₀.dualMap (l.symm x)) = l.symm x at H
    rw [H,l.apply_symm_apply]
  refine onColumns_of_tensor hf i d g v idem (fun k => Module.Dual S₀ (A k))
    (iso.trans Time.dualEnd) j₀' p₀' (fun k => (p k).dualMap) (fun k => (j k).dualMap)
    h₀' (fun k => Time.dual_split (j k) (p k) (h₁ k)) ?_ ?_ inj h e r₀ r₁
  · change Time.dualEnd (iso _) = _
    rw [mark₀, Time.dualEnd_free]
  · intro k
    change Time.dualEnd (iso _) = _
    rw [mark₁, Time.dualEnd_projector]

local notation "σ" => Equiv.swap (3 : V) 4

include hf idem h₀ h₁ mark₀ mark₁ inj h e r₀ r₁ in
theorem onColumns_of_opposite_marked
    (duals : ∀ k, Module.Dual S₀ (A k) ≃ₗ[S₀] A (σ k)) :
    OnColumns (c:=c) d (fun k => i (v k)) (fun k => A (σ k)) := by
  intro k
  obtain ⟨f⟩ := onColumns_of_opposite hf i d g v idem A iso j₀ p₀ j p h₀ h₁ mark₀ mark₁ inj h e r₀ r₁ k
  exact ⟨f.trans (duals k)⟩

include hf idem h₀ h₁ mark₀ mark₁ inj h e r₀ r₁ in
theorem onColumns_of_opposite_reindexed
    (duals : ∀ k, Module.Dual S₀ (A k) ≃ₗ[S₀] A (σ k)) :
    OnColumns (c:=c) d (fun k => i (v (k.map σ))) A := by
  intro k
  have hfix : σ (σ k) = k := Equiv.swap_apply_self _ _ k
  have atSwap := onColumns_of_opposite_marked hf i d g v idem A iso j₀ p₀ j p h₀ h₁ mark₀ mark₁
    inj h e r₀ r₁ duals (σ k)
  let W := Time.column (Local.time c) d (i (v (some (σ k)))) (i (v none))
  letI : Module S₀ W := (timeMap c).scalars (X:=W) (fun x => Time.column_time x)
  change Nonempty (W ≃ₗ[S₀] A k)
  change Nonempty (W ≃ₗ[S₀] A (σ (σ k))) at atSwap
  obtain ⟨w⟩ := atSwap
  have cast (a b : V) (hab : a = b) : A a ≃ₗ[S₀] A b := by
    subst b
    exact LinearEquiv.refl S₀ (A a)
  exact ⟨w.trans (cast _ _ hfix)⟩

#print axioms onColumns_of_opposite
#print axioms onColumns_of_opposite_marked
#print axioms onColumns_of_opposite_reindexed
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
