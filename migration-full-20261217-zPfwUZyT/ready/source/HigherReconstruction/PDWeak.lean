import HigherReconstruction.PCTopology
import HigherReconstruction.CompletedFiltration
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.Projective

/-!
# Continuous linear maps of weak duals are exactly transposes

Work with the dual of an arbitrary vector space, with the topology
of pointwise convergence into the discrete field. No restriction to
countable bases. At zero continuity of a functional gives a finite
test subspace; its double annihilator consists of actual evaluations.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

abbrev Dual (k V : Type u) [Field k] [AddCommGroup V] [Module k V] := V →ₗ[k] k

def weak (k V : Type u) [Field k] [AddCommGroup V] [Module k V] : TopologicalSpace (Dual k V) :=
  pointTopology (fun f x => f x)

def finiteTop (k V : Type u) [Field k] [AddCommGroup V] [Module k V] : TopologicalSpace (Dual k V) where
  IsOpen U := ∀ f ∈ U, ∃ s : Finset V, ∀ g : Dual k V, (∀ x ∈ s, g x = f x) → g ∈ U
  isOpen_univ _ _ := ⟨∅,fun _ _ => trivial⟩
  isOpen_inter U T hU hT f hf := by
    classical
    obtain ⟨s,hs⟩ := hU f hf.1
    obtain ⟨t,ht⟩ := hT f hf.2
    exact ⟨s∪t,fun g h => ⟨hs g (fun x hx => h x (Finset.mem_union_left _ hx)),
      ht g (fun x hx => h x (Finset.mem_union_right _ hx))⟩⟩
  isOpen_sUnion U hU f hf := by
    obtain ⟨T,hT,hf⟩ := Set.mem_sUnion.mp hf
    obtain ⟨s,hs⟩ := hU T hT f hf
    exact ⟨s,fun g h => Set.mem_sUnion.mpr ⟨T,hT,hs g h⟩⟩

theorem eval_continuous (x : V) :
    @Continuous (Dual k V) k (weak k V) ⊥ (fun f => f x) :=
  point_continuous (fun f : Dual k V => fun v => f v) x

theorem finite_eq (k V : Type u) [Field k] [AddCommGroup V] [Module k V] :
    finiteTop k V = weak k V := by
  classical
  apply le_antisymm
  · apply continuous_id_iff_le.mp
    apply continuous_point
    intro x
    rw [continuous_def]
    intro U _ f hf
    refine ⟨{x},fun g h => ?_⟩
    change g x ∈ U
    rw [h x (Finset.mem_singleton_self _)]
    exact hf
  · intro U hU
    letI := weak k V
    letI : TopologicalSpace k := ⊥
    letI : DiscreteTopology k := discreteTopology_bot _
    apply isOpen_iff_forall_mem_open.mpr
    intro f hf
    obtain ⟨s,hs⟩ := hU f hf
    let B (x : s) : Set (Dual k V) := {g | g x.val = f x.val}
    have hb (x : s) : IsOpen (B x) :=
      (isOpen_discrete ({f x.val} : Set k)).preimage (eval_continuous x.val)
    exact ⟨⋂ x, B x,fun g h => hs g (fun x hx => Set.mem_iInter.mp h ⟨x,hx⟩),
      isOpen_iInter_of_finite hb,Set.mem_iInter.mpr (fun _ => rfl)⟩

theorem continuous_eval_only (L : Dual k V →ₗ[k] k)
    (h : @Continuous _ _ (weak k V) ⊥ L) :
    ∃ x : V, ∀ f : Dual k V, L f = f x := by
  classical
  rw [← finite_eq] at h
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := discreteTopology_bot _
  letI := finiteTop k V
  have ho : @IsOpen _ (finiteTop k V) (L ⁻¹' ({0} : Set k)) :=
    (isOpen_discrete _).preimage h
  obtain ⟨s,hs⟩ := ho 0 (show L 0 = 0 from map_zero _)
  let p : Dual k V →ₗ[k] (s → k) := LinearMap.pi (fun i => Module.Dual.eval k V i.val)
  obtain ⟨t,ht⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  obtain ⟨m,hm⟩ := (L.comp t).exists_extend
  have hL (f : Dual k V) : L f = m (p f) := by
    have he : p.rangeRestrict (t (p.rangeRestrict f)) = p.rangeRestrict f :=
      LinearMap.congr_fun ht _
    have hz : L (f - t (p.rangeRestrict f)) = 0 := by
      apply hs
      intro x hx
      exact sub_eq_zero.mpr (congrArg (fun w : LinearMap.range p => w.val ⟨x,hx⟩) he.symm)
    exact (sub_eq_zero.mp ((map_sub L f _).symm.trans hz)).trans
      (LinearMap.congr_fun hm (p.rangeRestrict f)).symm
  refine ⟨∑ i : s, m ((Pi.single i (1 : k) : s → k)) • i.val,fun f => ?_⟩
  have heu : p f = ∑ i : s, f i.val • (Pi.single i (1 : k) : s → k) := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp [p]
    · intro a _ h
      simp [Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  rw [hL,heu,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

def transpose (f : V →ₗ[k] W) : Dual k W →ₗ[k] Dual k V := f.dualMap

theorem transpose_apply (f : V →ₗ[k] W) (g : Dual k W) (x : V) :
    transpose f g x = g (f x) := rfl

theorem transpose_continuous (f : V →ₗ[k] W) :
    @Continuous _ _ (weak k W) (weak k V) (transpose f) :=
  continuous_point _ (fun x => eval_continuous (f x))

theorem separates (U : Submodule k V) (v : V)
    (h : ∀ f : Dual k V, (∀ x ∈ U, f x = 0) → f v = 0) : v ∈ U := by
  by_contra hn
  obtain ⟨f,hf,he⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[k] k) hn (1:k)
  exact one_ne_zero (he.symm.trans (h f (fun x hx => LinearMap.congr_fun hf ⟨x,hx⟩)))

theorem separated {x y : V} (h : ∀ f : Dual k V, f x = f y) : x = y := by
  have hz := separates (⊥ : Submodule k V) (x-y) (fun f _ => by rw [map_sub,h,sub_self])
  exact sub_eq_zero.mp hz

theorem transpose_of_continuous (T : Dual k W →ₗ[k] Dual k V)
    (ht : @Continuous _ _ (weak k W) (weak k V) T) :
    ∃! f : V →ₗ[k] W, T = transpose f := by
  letI := weak k W
  letI := weak k V
  letI : TopologicalSpace k := ⊥
  choose f hf using fun x : V => continuous_eval_only ((Module.Dual.eval k V x).comp T)
    ((eval_continuous x).comp ht)
  have he (x : V) (g : Dual k W) : T g x = g (f x) := hf x g
  let g : V →ₗ[k] W := {
    toFun := f
    map_add' := fun x y => separated (k:=k) fun l => by rw [← he,map_add,map_add,← he,← he]
    map_smul' := fun r x => separated (k:=k) fun l => by rw [← he,map_smul,map_smul,← he]; rfl }
  refine ⟨g,LinearMap.ext fun l => LinearMap.ext fun x => he x l,?_⟩
  intro b hb
  apply LinearMap.ext; intro x
  exact separated (k:=k) fun l => (congrArg (fun u => u x) (LinearMap.congr_fun hb l)).symm.trans (he x l)

#print axioms finite_eq
#print axioms continuous_eval_only
#print axioms transpose_continuous
#print axioms transpose_of_continuous
end HigherReconstruction.PCDual
