import HigherReconstruction.PDCoordinates

/-!
# Completed tensor as a limit over all pairs of finite coordinate quotients

Each point in the limit is a genuine tensor in a finite-dimensional
quotient pair. The transition maps are tensor products of restrictions,
not a bespoke compatibility relation on matrices.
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
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

abbrev Pair (I J : Type u) := Finset I × Finset J

abbrev Jet (k : Type u) [Field k] (a : Pair I J) := (a.1 → k) ⊗[k] (a.2 → k)

def chart (k : Type u) [Field k] (a : Pair I J) : Jet k a ≃ₗ[k] a.1 → a.2 → k :=
  TensorProduct.comm k _ _ ≪≫ₗ
    TensorProduct.piRight k k (a.2 → k) (fun _ : a.1 => k) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ => TensorProduct.rid k (a.2 → k))

theorem chart_pure (a : Pair I J) (f : a.1 → k) (g : a.2 → k) (i : a.1) (j : a.2) :
    chart k a (f⊗ₜ[k]g) i j = f i * g j := rfl

def inc {s t : Finset I} (h : s ⊆ t) (i : s) : t := ⟨i.val,h i.property⟩

def drop (k : Type u) [Field k] {s t : Finset I} (h : s ⊆ t) : (t → k) →ₗ[k] s → k :=
  LinearMap.pi (fun i => LinearMap.proj (inc h i))

def down (k : Type u) [Field k] {a b : Pair I J} (h : a ≤ b) : Jet k b →ₗ[k] Jet k a :=
  TensorProduct.map (drop k h.1) (drop k h.2)

theorem chart_down {a b : Pair I J} (h : a ≤ b) (z : Jet k b) (i : a.1) (j : a.2) :
    chart k a (down k h z) i j = chart k b z (inc h.1 i) (inc h.2 j) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  | tmul x y => rw [down,TensorProduct.map_tmul,chart_pure,chart_pure]; rfl

def limit (k I J : Type u) [Field k] : Submodule k (∀ a : Pair I J, Jet k a) where
  carrier := {f | ∀ a b (h : a ≤ b), down k h (f b) = f a}
  zero_mem' := by intro a b h;exact map_zero _
  add_mem' := by intro f g hf hg a b h; simp only [Pi.add_apply,map_add,hf a b h,hg a b h]
  smul_mem' := by intro c f hf a b h; simp only [Pi.smul_apply,map_smul,hf a b h]

def topology (k I J : Type u) [Field k] := pointTopology (fun f : limit k I J => f.val)

variable (b : Module.Basis I k V) (c : Module.Basis J k W)
def restrict (a : Pair I J) : Dual k (V ⊗[k] W) →ₗ[k] Jet k a :=
  (chart k a).symm.toLinearMap.comp
    (LinearMap.pi (fun i => LinearMap.pi (fun j => Module.Dual.eval k _
      (b i.val ⊗ₜ[k] c j.val))))

theorem restrict_apply (a : Pair I J) (l : Dual k (V ⊗[k] W)) (i : a.1) (j : a.2) :
    chart k a (restrict b c a l) i j = l (b i.val ⊗ₜ[k] c j.val) := by
  simp only [restrict,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

def toLimit : Dual k (V ⊗[k] W) →ₗ[k] limit k I J :=
  (LinearMap.pi (fun a => restrict b c a)).codRestrict _ (by
    intro l a a' h
    apply (chart k a).injective
    funext i j
    change chart k a (down k h (restrict b c a' l)) i j = chart k a (restrict b c a l) i j
    rw [chart_down, restrict_apply, restrict_apply]; rfl)

def singleton (i : I) (j : J) : Pair I J := ({i},{j})

def get (f : limit k I J) (p : I × J) : k :=
  chart k (singleton p.1 p.2) (f.val (singleton p.1 p.2))
    ⟨p.1, Finset.mem_singleton_self _⟩ ⟨p.2, Finset.mem_singleton_self _⟩

theorem get_eq (f : limit k I J) (a : Pair I J) (i : a.1) (j : a.2) :
    get f (i.val,j.val) = chart k a (f.val a) i j := by
  have h : singleton i.val j.val ≤ a :=
    ⟨Finset.singleton_subset_iff.mpr i.property,Finset.singleton_subset_iff.mpr j.property⟩
  unfold get
  rw [← f.property _ _ h,chart_down];rfl

theorem bijective : Function.Bijective (toLimit b c) := by
  constructor
  · intro f g h
    apply (b.tensorProduct c).ext
    rintro ⟨i,j⟩
    let a := singleton i j
    let i' : a.1 := ⟨i,Finset.mem_singleton_self _⟩
    let j' : a.2 := ⟨j,Finset.mem_singleton_self _⟩
    have he : chart k a (restrict b c a f) i' j' = chart k a (restrict b c a g) i' j' :=
      congrArg (fun u : limit k I J => chart k a (u.val a) i' j') h
    rw [restrict_apply,restrict_apply] at he
    rw [Module.Basis.tensorProduct_apply]
    exact he
  · intro f
    refine ⟨(b.tensorProduct c).constr k (get f), ?_⟩
    apply Subtype.ext;funext a
    apply (chart k a).injective;funext i j
    change chart k a (restrict b c a ((b.tensorProduct c).constr k (get f))) i j = _
    rw [restrict_apply,← Module.Basis.tensorProduct_apply, Module.Basis.constr_basis,get_eq]

def compare : Dual k (V ⊗[k] W) ≃ₗ[k] limit k I J :=
  LinearEquiv.ofBijective (toLimit b c) (bijective b c)

#print axioms compare
end Rect
end HigherReconstruction.PCDual

