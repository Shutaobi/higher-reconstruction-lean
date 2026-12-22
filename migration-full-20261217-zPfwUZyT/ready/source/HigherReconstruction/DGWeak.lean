import HigherReconstruction.PDMultiplicative

/-!
# Extending identities from dense pairs of functionals

A weak coordinate of a variable l is evaluation at one test. No
assertion that completed tensors are finite sums of pure tensors
appears in this extension principle.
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
  {A : Discrete k V} {B : Discrete k W} {C : Discrete k X}


def Responsive (f : Dual k V → Dual k W) : Prop :=
  ∀ w : W, ∃ v : V, ∀ l, f l w = l v

namespace Responsive

theorem id (k V : Type u) [Field k] [AddCommGroup V] [Module k V] :
    Responsive (fun x : Dual k V => x) := fun v => ⟨v,fun _ => rfl⟩

theorem zero (k V W : Type u) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] :
    Responsive (fun _ : Dual k V => (0 : Dual k W)) :=
  fun _ => ⟨0,fun f => (map_zero f).symm⟩

theorem pre (f : W →ₗ[k] V) : Responsive (transpose f) :=
  fun w => ⟨f w,fun _ => rfl⟩

theorem then_map {f : Dual k V → Dual k W} {g : Dual k W → Dual k X}
    (hf : Responsive f) (hg : Responsive g) : Responsive (fun x => g (f x)) := by
  intro u
  obtain ⟨w,hw⟩ := hg u
  obtain ⟨v,hv⟩ := hf w
  exact ⟨v,fun l => (hw (f l)).trans (hv l)⟩

theorem add {f g : Dual k V → Dual k W} (hf : Responsive f) (hg : Responsive g) :
    Responsive (fun x => f x + g x) := by
  intro u
  obtain ⟨v,hv⟩ := hf u
  obtain ⟨w,hw⟩ := hg u
  exact ⟨v+w,fun l => by rw [LinearMap.add_apply,hv,hw,map_add]⟩

theorem neg {f : Dual k V → Dual k W} (hf : Responsive f) :
    Responsive (fun x => -f x) := by
  intro u
  obtain ⟨v,hv⟩ := hf u
  exact ⟨-v,fun l => by rw [LinearMap.neg_apply,hv,map_neg]⟩

theorem pairL (y : Dual k W) : Responsive (fun x : Dual k V => pairing x y) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0,fun l => by rw [map_zero,map_zero]⟩
  | add a b ha hb =>
    obtain ⟨v,hv⟩ := ha
    obtain ⟨w,hw⟩ := hb
    exact ⟨v+w,fun l => by rw [map_add,hv,hw,map_add]⟩
  | tmul v w => exact ⟨y w • v,fun l => by rw [pairing_apply,map_smul,smul_eq_mul,mul_comm]⟩

theorem pairR (x : Dual k V) : Responsive (fun y : Dual k W => pairing x y) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0,fun l => by rw [map_zero,map_zero]⟩
  | add a b ha hb =>
    obtain ⟨v,hv⟩ := ha
    obtain ⟨w,hw⟩ := hb
    exact ⟨v+w,fun l => by rw [map_add,hv,hw,map_add]⟩
  | tmul v w => exact ⟨x v • w,fun l => by rw [pairing_apply,map_smul,smul_eq_mul]⟩

theorem mulL (p : Arrow A (B.tensor C)) (z : Dual k X) :
    Responsive (fun y => p.mulTest y z) :=
  (pairL z).then_map (pre p.f)

theorem mulR (p : Arrow A (B.tensor C)) (y : Dual k W) :
    Responsive (fun z => p.mulTest y z) :=
  (pairR y).then_map (pre p.f)

theorem dense {f g : Dual k (V ⊗[k] W) → Dual k X} (hf : Responsive f)
    (hg : Responsive g) (h : ∀ x y, f (pairing x y) = g (pairing x y))
    (z : Dual k (V ⊗[k] W)) : f z = g z := by
  apply LinearMap.ext;intro u
  obtain ⟨v,hv⟩ := hf u
  obtain ⟨w,hw⟩ := hg u
  have he : v=w := by
    apply pair_ext
    intro x y
    rw [← hv,← hw,h]
  rw [hv,hw,he]

#print axioms dense
#print axioms mulL
end Responsive

namespace Cell

def MatchAt (S : ℕ → Cell k) (i j : ℕ) (x : (S i).E) (y : (S j).E) : Prop :=
  ∃ h : i=j, (h ▸ x : (S j).E) = y

namespace MatchAt
variable {S U : ℕ → Cell k} {i j : ℕ} {x : (S i).E} {y : (S j).E}

theorem same {x y : (S i).E} : MatchAt S i i x y ↔ x = y := by
  constructor
  · rintro ⟨h,he⟩;exact he
  · intro h;exact ⟨rfl,h⟩

theorem next (h : MatchAt S i j x y) (f : ∀ n, (S n).E → (U (n+1)).E) :
    MatchAt U (i+1) (j+1) (f i x) (f j y) := by
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨rfl,rfl⟩

theorem apply {T : Type u} (h : MatchAt S i j x y) (f : ∀ n, (S n).E → T) :
    f i x = f j y := by
  obtain ⟨rfl,rfl⟩ := h
  rfl

theorem dense {f : Dual k (V ⊗[k] W) → (S i).E}
    {g : Dual k (V ⊗[k] W) → (S j).E} (hij : i=j)
    (hf : Responsive f) (hg : Responsive g)
    (h : ∀ x y, MatchAt S i j (f (pairing x y)) (g (pairing x y)))
    (z : Dual k (V ⊗[k] W)) : MatchAt S i j (f z) (g z) := by
  subst j
  exact same.mpr (hf.dense hg (fun x y => same.mp (h x y)) z)

#print axioms dense
end MatchAt
end Cell
end HigherReconstruction.PCDual
