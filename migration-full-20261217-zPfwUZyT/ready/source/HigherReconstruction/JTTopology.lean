import HigherReconstruction.JTCompare

/-!
# The identification has the original weak and jet topologies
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

variable {A B C P : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup P] [Module k P]
  {J L : ℕ → Type u} [∀ i, AddCommGroup (J i)] [∀ i, Module k (J i)]
  [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
  {cut : ∀ n, A →ₗ[k] J n} {cut' : ∀ n, B →ₗ[k] L n}
  {ι κ : Type u}

variable {f : A →ₗ[k] Dual k V} {D : View A P J}

namespace Display
variable (d : Display cut D) (h : Tests cut f)

theorem continuous : @Continuous _ _ D.topology (weak k V) (d.iso h) := by
  apply point_factor (fun x n => D.out n x) (fun l : Dual k V => fun v => l v) (d.iso h)
  intro v
  obtain ⟨n,hn⟩ := h.read v
  exact ⟨n,fun j => f (D.choose n j) v,fun x => d.value_at h x v n hn _ (d.sample _ x)⟩

theorem inverse : @Continuous _ _ (weak k V) D.topology (d.iso h).symm := by
  apply continuous_point
  intro n
  rw [← finite_eq,continuous_def]
  intro U _ x hx
  obtain ⟨t,ht⟩ := d.controls h n
  refine ⟨t,?_⟩
  intro y hy
  have he : D.out n ((d.iso h).symm y) = D.out n ((d.iso h).symm x) := by
    apply ht
    intro v hv
    change d.iso h ((d.iso h).symm y) v = d.iso h ((d.iso h).symm x) v
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact hy v hv
  change D.out n ((d.iso h).symm y) ∈ U
  rw [he]
  exact hx

include d h in
theorem ext {F G : P → Dual k W}
    (hF : @Continuous _ _ D.topology (weak k W) F)
    (hG : @Continuous _ _ D.topology (weak k W) G)
    (e : ∀ a, F (D.put a) = G (D.put a)) (x : P) : F x = G x := by
  letI := D.topology
  letI := weak k V
  letI := weak k W
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := discreteTopology_bot _
  apply LinearMap.ext;intro v
  have fixed (H : P → Dual k W) (hH : Continuous H) :
      ∃ t : Finset V, ∀ a, (∀ w∈t, f a w=d.iso h x w) → H (D.put a) v = H x v := by
    have ho := (isOpen_discrete ({H x v} : Set k)).preimage
      (((eval_continuous v).comp hH).comp (d.inverse h))
    rw [← finite_eq] at ho
    obtain ⟨t,ht⟩ := ho (d.iso h x) (by
      change H ((d.iso h).symm (d.iso h x)) v = H x v
      rw [LinearEquiv.symm_apply_apply])
    refine ⟨t,fun a ha => ?_⟩
    have hh := ht (f a) ha
    change H ((d.iso h).symm (f a)) v = H x v at hh
    rwa [← d.iso_put h a,LinearEquiv.symm_apply_apply] at hh
  obtain ⟨t,ht⟩ := fixed F hF
  obtain ⟨s,hs⟩ := fixed G hG
  obtain ⟨a,ha⟩ := h.dense (d.iso h x) (t∪s)
  rw [← ht a (fun w hw => ha w (Finset.mem_union_left _ hw)),
      ← hs a (fun w hw => ha w (Finset.mem_union_right _ hw)),e]

#print axioms continuous
#print axioms inverse
#print axioms ext
end Display
end Joint
end HigherReconstruction.PCDual
