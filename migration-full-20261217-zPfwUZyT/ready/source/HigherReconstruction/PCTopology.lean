import HigherReconstruction.PCJetLimit

/-!
# The actual linear and inverse limit topologies

The topology on the all-open-pairs tensor is the subspace topology from
the product of discrete quotient tensors. The cofinal comparison is a
homeomorphism, not just a vector-space bijection.
-/
noncomputable section
namespace HigherReconstruction.PCTensor
open HigherReconstruction.CompletedBarBirthLimit
open scoped TensorProduct
universe u v w i j

section Point
variable {Z : Type u} {W : Type v} {A : Type i} {B : Type j}
  {X : A → Type w} {Y : B → Type*}
variable (p : Z → ∀ a, X a)

def pointTopology : TopologicalSpace Z := by
  letI : ∀ a, TopologicalSpace (X a) := fun _ => ⊥
  exact TopologicalSpace.induced p inferInstance

theorem continuous_point {t : TopologicalSpace W} {f : W → Z}
    (h : ∀ a, @Continuous W (X a) t ⊥ (fun w => p (f w) a)) :
    @Continuous W Z t (pointTopology p) f := by
  letI : ∀ a, TopologicalSpace (X a) := fun _ => ⊥
  exact continuous_induced_rng.mpr (continuous_pi h)

theorem point_continuous (a : A) :
    @Continuous Z (X a) (pointTopology p) ⊥ (fun z => p z a) := by
  letI : ∀ a, TopologicalSpace (X a) := fun _ => ⊥
  letI := pointTopology p
  exact (continuous_apply a).comp (continuous_induced_dom (f:=p))

theorem point_factor (q : W → ∀ b, Y b) (f : Z → W)
    (h : ∀ b, ∃ a, ∃ g : X a → Y b, ∀ z, q (f z) b = g (p z a)) :
    @Continuous Z W (pointTopology p) (pointTopology q) f := by
  apply continuous_point
  intro b
  obtain ⟨a,g,hg⟩ := h b
  have he : (fun z => q (f z) b) = g ∘ (fun z => p z a) := funext hg
  rw [he]
  letI : TopologicalSpace (X a) := ⊥
  letI : TopologicalSpace (Y b) := ⊥
  letI := pointTopology p
  have hc : @Continuous (X a) (Y b) ⊥ ⊥ g := by
    letI : TopologicalSpace (X a) := ⊥
    letI : DiscreteTopology (X a) := discreteTopology_bot _
    exact continuous_of_discreteTopology
  exact hc.comp (point_continuous p a)

end Point

section Charts
variable {R P M : Type u} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
variable {X Y : ℕ → Type u} [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module R (Y i)]

def completedTopology (F : Basis R P) (G : Basis R M) : TopologicalSpace (Completed F G) :=
  pointTopology (fun x : Completed F G => x.val)

def seqTopology (d : ∀ i, X (i+1) →ₗ[R] X i) : TopologicalSpace (sequences d) :=
  pointTopology (fun x : sequences d => x.val)

namespace Chart
variable (C : Chart R P X) (D : Chart R M Y)

def limitTopology := pointTopology (fun x : TensorLimit C D => x.val)

theorem topology_eq : C.basis.topology = pointTopology (fun x n => C.cut n x) := by
  apply le_antisymm
  · letI : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
    letI := C.basis.topology
    apply continuous_iff_le_induced.mp
    apply continuous_pi
    intro i
    rw [continuous_def]
    intro s _
    change ∀ x, C.cut i x ∈ s → ∃ n, ∀ y, y - x ∈ C.basis.atLevel n → C.cut i y ∈ s
    refine fun x hx => ⟨i,fun y hy => ?_⟩
    have he : C.cut i (y-x) = 0 := hy
    rw [map_sub,sub_eq_zero] at he
    exact he.symm ▸ hx
  · intro s hs
    letI := pointTopology (fun x n => C.cut n x)
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨n,hn⟩ := hs x hx
    letI : TopologicalSpace (X n) := ⊥
    have h₀ : @IsOpen (X n) ⊥ {C.cut n x} := by
      letI : TopologicalSpace (X n) := ⊥
      letI : DiscreteTopology (X n) := discreteTopology_bot _
      exact isOpen_discrete _
    have hc : @Continuous P (X n) (pointTopology (fun x n => C.cut n x)) ⊥ (C.cut n) :=
      point_continuous (fun x n => C.cut n x) n
    refine ⟨(C.cut n) ⁻¹' {C.cut n x},?_,h₀.preimage hc,rfl⟩
    intro y hy
    apply hn
    exact LinearMap.mem_ker.mpr ((map_sub _ y x).trans (sub_eq_zero.mpr (show C.cut n y = C.cut n x from hy)))

theorem limit_continuous :
    @Continuous _ _ (completedTopology C.basis D.basis) (limitTopology C D) (limitEquiv C D) :=
  point_factor _ _ _ (fun n => ⟨diag C.basis D.basis n,fibers C D n,fun _ => rfl⟩)

theorem inverse_fiber (x : TensorLimit C D) {a : Pair C.basis D.basis} {n : ℕ}
    (h : diag C.basis D.basis n ≤ a) :
    ((limitEquiv C D).symm x).val a = down h ((fibers C D n).symm (x.val n)) := by
  let y := (limitEquiv C D).symm x
  have he : fibers C D n (y.val (diag C.basis D.basis n)) = x.val n :=
    congrArg (fun z : TensorLimit C D => z.val n) ((limitEquiv C D).apply_symm_apply x)
  have hv := (fibers C D n).eq_symm_apply.mpr he
  exact (y.property _ _ h).symm.trans (congrArg (down h) hv)

theorem inverse_continuous :
    @Continuous _ _ (limitTopology C D) (completedTopology C.basis D.basis) (limitEquiv C D).symm := by
  apply point_factor
  intro a
  obtain ⟨n,h⟩ := cofinal C.basis D.basis a
  exact ⟨n,fun v => down h ((fibers C D n).symm v),fun x => inverse_fiber C D x h⟩

#print axioms topology_eq
#print axioms limit_continuous
#print axioms inverse_continuous
end Chart
end Charts
end HigherReconstruction.PCTensor

