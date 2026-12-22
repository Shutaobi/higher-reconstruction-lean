import HigherReconstruction.JTTests

/-!
# Tensoring presentations

No dimension bound on the factors or finite-generation assumption. The
tensor of ordinary vectors is only dense on the weak dual of tensor
tests. Finite rectangles give the two cofinality directions.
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

namespace Tests
variable {f : A →ₗ[k] Dual k V} {g : B →ₗ[k] Dual k W}
  (b : Module.Basis ι k V) (c : Module.Basis κ k W)

def join (f : A →ₗ[k] Dual k V) (g : B →ₗ[k] Dual k W) :
    A⊗[k]B →ₗ[k] Dual k (V⊗[k]W) := inclusion.comp (TensorProduct.map f g)

theorem join_pure (a : A) (y : B) :
    join f g (a⊗ₜ[k]y) = pairing (f a) (g y) := rfl

theorem restrict_join (s : Finset ι) (t : Finset κ) (x : A⊗[k]B) :
    Rect.restrict b c (s,t) (join f g x) =
      TensorProduct.map (lookup f b s) (lookup g c t) x := by
  rw [join,LinearMap.comp_apply,Rect.quotient_tensor,TensorProduct.map_map]
  rfl

theorem same_rect (t : Finset (V⊗[k]W)) :
    ∃ a : Rect.Pair ι κ, ∀ l m : Dual k (V⊗[k]W),
      Rect.restrict b c a l = Rect.restrict b c a m → ∀ v ∈ t, l v = m v := by
  obtain ⟨s,hs⟩ := Rect.finitely_controlled (b.tensorProduct c) t
  exact ⟨(s.image Prod.fst,s.image Prod.snd),fun l m h =>
    hs l m (Rect.finite_control b c s l m h)⟩

set_option maxHeartbeats 800000 in
theorem through_rect (s : Finset ι) (t : Finset κ) :
    ∃ r : Finset (V⊗[k]W), ∀ l m : Dual k (V⊗[k]W),
      (∀ v ∈ r, l v=m v) → Rect.restrict b c (s,t) l = Rect.restrict b c (s,t) m := by
  refine ⟨(s ×ˢ t).image (fun p => b p.1 ⊗ₜ[k] c p.2),?_⟩
  intro l m h
  apply (Rect.chart k (s,t)).injective
  funext i j
  rw [Rect.restrict_apply,Rect.restrict_apply]
  exact h _ (Finset.mem_image.mpr ⟨(i.val,j.val),Finset.mem_product.mpr ⟨i.property,j.property⟩,rfl⟩)

variable (h : Tests cut f) (h' : Tests cut' g)
include h h'
set_option maxHeartbeats 800000 in
theorem tensor : Tests (k:=k) (A:=A⊗[k]B) (J:=fun n => J n⊗[k]L n)
    (fun n => TensorProduct.map (cut n) (cut' n)) (join f g) := by
  let u := Module.Free.chooseBasis k V
  let v := Module.Free.chooseBasis k W
  constructor
  · exact fun n => TensorProduct.map_surjective (h.onto n) (h'.onto n)
  · intro i j hij a y he
    obtain ⟨p,hp⟩ := through (cut j) (cut i) (h.onto j) (h.lower i j hij)
    obtain ⟨q,hq⟩ := through (cut' j) (cut' i) (h'.onto j) (h'.lower i j hij)
    have he' := congrArg (TensorProduct.map p q) he
    rw [TensorProduct.map_map,TensorProduct.map_map,hp,hq] at he'
    exact he'
  · intro l t
    obtain ⟨⟨s,r⟩,hs⟩ := same_rect u v t
    obtain ⟨x,hx⟩ := TensorProduct.map_surjective (h.lookup_onto u s)
      (h'.lookup_onto v r) (Rect.restrict u v (s,r) l)
    exact ⟨x,hs _ _ ((restrict_join u v s r x).trans hx)⟩
  · intro w
    obtain ⟨⟨s,r⟩,hr⟩ := same_rect u v {w}
    obtain ⟨n,hn⟩ := h.via_cut u s
    obtain ⟨m,hm⟩ := h'.via_cut v r
    obtain ⟨p,hp⟩ := hn (max n m) (le_max_left _ _)
    obtain ⟨q,hq⟩ := hm (max n m) (le_max_right _ _)
    refine ⟨max n m,?_⟩
    intro x y he
    refine hr _ _ ?_ w (Finset.mem_singleton_self _)
    rw [restrict_join,restrict_join,← hp,← hq,TensorProduct.map_comp,
      LinearMap.comp_apply,LinearMap.comp_apply,he]
  · intro n
    obtain ⟨s,p,hp⟩ := h.via_lookup u n
    obtain ⟨t,q,hq⟩ := h'.via_lookup v n
    obtain ⟨r,hr⟩ := through_rect u v s t
    refine ⟨r,?_⟩
    intro x y he
    have hxy := hr _ _ he
    rw [restrict_join,restrict_join] at hxy
    rw [← hp,← hq,TensorProduct.map_comp,LinearMap.comp_apply,LinearMap.comp_apply,hxy]

#print axioms tensor
end Tests
end Joint
end HigherReconstruction.PCDual
