import HigherReconstruction.PDRectangle

/-!
# The dual tensor comparison respects the inverse limit topology

A finite set of test vectors in V⊗W is controlled by finitely many
pairs of basis indices, hence by a single finite rectangle.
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

variable {I J : Type u}
open scoped Classical

namespace Rect
variable (b : Module.Basis I k V) (c : Module.Basis J k W)

theorem compare_continuous :
    @Continuous _ _ (weak k (V ⊗[k] W)) (topology k I J) (compare b c) := by
  apply continuous_point;intro a
  change @Continuous _ _ (weak k (V ⊗[k] W)) ⊥ (restrict b c a)
  rw [continuous_def]
  intro U _
  apply (weak_iff (b.tensorProduct c) _).mpr
  intro g hg
  refine ⟨a.1 ×ˢ a.2,fun l h => ?_⟩
  change restrict b c a l ∈ U
  have he : restrict b c a l = restrict b c a g := by
    apply (chart k a).injective;funext i j
    have q := congrFun h (⟨(i.val,j.val),Finset.mem_product.mpr ⟨i.property,j.property⟩⟩ :
      ↥(a.1 ×ˢ a.2))
    rw [restrict_apply,restrict_apply,← Module.Basis.tensorProduct_apply]
    exact q
  rw [he]; exact hg

theorem finite_control (s : Finset (I × J)) (l l' : Dual k (V ⊗[k] W))
    (he : restrict b c (s.image Prod.fst,s.image Prod.snd) l =
      restrict b c (s.image Prod.fst,s.image Prod.snd) l') :
    cut (b.tensorProduct c) s l = cut (b.tensorProduct c) s l' := by
  funext p
  let a := (s.image Prod.fst,s.image Prod.snd)
  let i : a.1 := ⟨p.val.1,Finset.mem_image_of_mem _ p.property⟩
  let j : a.2 := ⟨p.val.2,Finset.mem_image_of_mem _ p.property⟩
  have q : chart k a (restrict b c a l) i j = chart k a (restrict b c a l') i j :=
    congrArg (fun z => chart k a z i j) he
  rw [restrict_apply,restrict_apply] at q
  rw [cut_apply,cut_apply,Module.Basis.tensorProduct_apply']
  exact q

theorem inverse_continuous :
    @Continuous _ _ (topology k I J) (weak k (V ⊗[k] W)) (compare b c).symm := by
  rw [continuous_def]
  intro U h
  letI := topology k I J
  apply isOpen_iff_forall_mem_open.mpr
  intro f hf
  obtain ⟨s,hs⟩ := (weak_iff (b.tensorProduct c) _).mp h ((compare b c).symm f) hf
  let a : Pair I J := (s.image Prod.fst,s.image Prod.snd)
  letI : TopologicalSpace (Jet k a) := ⊥
  letI : DiscreteTopology (Jet k a) := discreteTopology_bot _
  have hc : Continuous (fun g : limit k I J => g.val a) :=
    point_continuous (fun g : limit k I J => g.val) a
  refine ⟨{g : limit k I J | g.val a = f.val a},?_,
    (isOpen_discrete ({f.val a} : Set (Jet k a))).preimage hc,rfl⟩
  intro g hg
  apply hs
  apply finite_control b c
  change ((compare b c) ((compare b c).symm g)).val a =
    ((compare b c) ((compare b c).symm f)).val a
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact hg

theorem homeomorph :
    @Continuous _ _ (weak k (V ⊗[k] W)) (topology k I J) (compare b c) ∧
    @Continuous _ _ (topology k I J) (weak k (V ⊗[k] W)) (compare b c).symm :=
  ⟨compare_continuous b c,inverse_continuous b c⟩

#print axioms homeomorph
end Rect
end HigherReconstruction.PCDual

