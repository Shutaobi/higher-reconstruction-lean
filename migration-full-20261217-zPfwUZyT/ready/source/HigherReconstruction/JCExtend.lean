import HigherReconstruction.JTTests

/-!
# Linear extensions out of tensor words by transposition

The conclusion is an actual map on test spaces. No assumptions about
algebraic generation of the completed tensor are used.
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
namespace ChartTest

variable {A : Type u} [AddCommGroup A] [Module k A]
  {J : ℕ → Type u} [∀ n, AddCommGroup (J n)] [∀ n, Module k (J n)]

variable {cut : ∀ n, A →ₗ[k] J n} {f : A →ₗ[k] Dual k V}
  (h : Tests cut f)
include h

theorem separate {x y : V} (e : ∀ a, f a x=f a y) : x=y := by
  apply separated (k:=k)
  intro l
  obtain ⟨a,ha⟩ := h.dense l {x,y}
  rw [← ha x (by simp),← ha y (by simp),e]

theorem probe (g : A →ₗ[k] k) (n : ℕ)
    (hg : ∀ a b, cut n a = cut n b → g a=g b) :
    ∃ v, ∀ a, f a v = g a := by
  let u := Module.Free.chooseBasis k V
  obtain ⟨s,ι,hι⟩ := h.via_lookup u n
  obtain ⟨d,hd⟩ := through _ _ (h.onto n) hg
  let p := d.comp ι
  have hc : @Continuous _ _ (weak k V) ⊥ (p.comp (Rect.cut u s)) := by
    letI := weak k V
    letI : TopologicalSpace (s → k) := ⊥
    letI : DiscreteTopology (s → k) := discreteTopology_bot _
    letI : TopologicalSpace k := ⊥
    exact (continuous_of_discreteTopology (f:=p)).comp (Rect.cut_continuous u s)
  obtain ⟨v,hv⟩ := continuous_eval_only _ hc
  refine ⟨v,?_⟩
  intro a
  rw [← hv]
  change d ((ι.comp (Tests.lookup f u s)) a) = _
  rw [hι]
  exact LinearMap.congr_fun hd a

theorem pre (g : A →ₗ[k] Dual k W)
    (hg : ∀ w : W, ∃ n, ∀ a b, cut n a = cut n b → g a w=g b w) :
    ∃ p : W →ₗ[k] V, ∀ a, transpose p (f a) = g a := by
  have he (w : W) : ∃ v, ∀ a, f a v = g a w := by
    obtain ⟨n,hn⟩ := hg w
    exact probe h ((Module.Dual.eval k W w).comp g) n hn
  choose p hp using he
  let r : W →ₗ[k] V := {
    toFun := p
    map_add' := by
      intro x y
      apply separate h;intro a
      rw [hp,map_add,map_add,hp,hp]
    map_smul' := by
      intro c x
      apply separate h;intro a
      rw [hp,map_smul,map_smul,hp]
      rfl }
  exact ⟨r,fun a => LinearMap.ext (fun w => hp w a)⟩

#print axioms pre
#print axioms probe
end ChartTest
end Joint
end HigherReconstruction.PCDual
