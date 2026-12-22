import HigherReconstruction.AbsoluteYonedaLift

/-!
# Independence from arbitrary equivariant chain lifts

A free choice of a lift could in principle change a putative multiplication.
The signed differential equations force every lift to give the same
answer after composition with *any* cocycle. This proof uses no general
derived-category comparison or existence-of-homotopy assertion.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture
open Finsupp
universe u
variable {k : Type u} [Field k] {F G : Maps k}

def pImage (F : Maps k) (n : ℕ) := F 0 (genP n)
def hImage (F : Maps k) (n : ℕ) := F 1 (genH n)
def obs (x : P k) := specialize x.1

theorem obs_ext {x y : P k} (h0 : aug x = aug y)
    (h1 : lower k (obs x) = lower k (obs y)) : obs x = obs y :=
  jets_ext_zero_lower h0 h1

theorem chain_p_zero (hf : ChainMap F) : d 0 (pImage F 0) = 0 := by
  rw [pImage, ← hf.dAct,d_p_zero,map_zero]

theorem chain_p_succ (hf : ChainMap F) (n : ℕ) :
    d 0 (pImage F (n+1)) = shiftA 0 (pImage F n) := by
  rw [pImage, ← hf.dAct,d_p,hf.aAct]; rfl

theorem chain_h_zero (hf : ChainMap F) :
    d 1 (hImage F 0) = shiftS (pImage F 0) - pImage F 0 := by
  rw [hImage,← hf.dAct,d_eta_zero,map_sub]
  rw [show (1:ℤ)+1=0+2 by decide,hf.uAct,hf.sAct]; rfl

theorem chain_h_succ (hf : ChainMap F) (n : ℕ) :
    d 1 (hImage F (n+1)) =
      shiftS (pImage F (n+1)) - pImage F (n+1) + shiftA 1 (hImage F n) := by
  rw [hImage,← hf.dAct,d_eta,map_add,map_sub,hf.aAct]
  rw [show (1:ℤ)+1=0+2 by decide,hf.uAct,hf.sAct]; rfl

theorem lower_p_zero (hf : ChainMap F) : lower k (obs (pImage F 0)) = 0 := by
  have h := congrArg (fun x : P k => specialize x.2.1) (chain_p_zero hf)
  simpa [d,d₀_apply,obs] using h

theorem lower_p_succ (hf : ChainMap F) (n : ℕ) :
    lower k (obs (pImage F (n+1))) = obs (pImage F n) := by
  have h := congrArg (fun x : P k => specialize x.2.1) (chain_p_succ hf n)
  simpa [d,d₀_apply,shiftA,shiftA₀_apply,obs] using h

theorem lower_h_zero (hf : ChainMap F) : lower k (obs (hImage F 0)) = 0 := by
  have h := congrArg (fun x : P k => specialize x.2.1) (chain_h_zero hf)
  simpa [d,d₀_apply,shiftS_apply,obs] using h

theorem lower_h_succ (hf : ChainMap F) (n : ℕ) :
    lower k (obs (hImage F (n+1))) = obs (hImage F n) := by
  have h := congrArg (fun x : P k => specialize x.2.1) (chain_h_succ hf n)
  simpa [d,d₀_apply,shiftS_apply,shiftA,shiftA₀_apply,obs] using h

/-- The period component of d gives (s−1)·C_h = (s−1)·A_p.
Cancelling here uses true injectivity on finite Laurent columns. -/
theorem eta_forced (hf : ChainMap F) (n : ℕ) : (hImage F n).2.2.1 = (pImage F n).1 := by
  apply B_injective
  cases n with
  | zero =>
    have h := congrArg Prod.fst (chain_h_zero hf)
    simpa [d,d₀_apply,shiftS_apply,B_eq] using h
  | succ n =>
    have h := congrArg Prod.fst (chain_h_succ hf n)
    simpa [d,d₀_apply,shiftS_apply,shiftA,shiftA₀_apply,B_eq] using h

theorem p_forced (hf : ChainMap F) (hg : ChainMap G)
    (ha : ∀ j x, aug (F j x) = aug (G j x)) (n : ℕ) :
    obs (pImage F n) = obs (pImage G n) := by
  induction n with
  | zero => exact obs_ext (ha _ _) (by rw [lower_p_zero hf,lower_p_zero hg])
  | succ n ih => exact obs_ext (ha _ _) (by rw [lower_p_succ hf,lower_p_succ hg,ih])

theorem h_forced (hf : ChainMap F) (hg : ChainMap G)
    (ha : ∀ j x, aug (F j x) = aug (G j x)) (n : ℕ) :
    obs (hImage F n) = obs (hImage G n) := by
  induction n with
  | zero => exact obs_ext (ha _ _) (by rw [lower_h_zero hf,lower_h_zero hg])
  | succ n ih => exact obs_ext (ha _ _) (by rw [lower_h_succ hf,lower_h_succ hg,ih])

/-- Any two lifts of the same representative act identically on cochains. -/
theorem precompose_independent (g : cochains k 0) (hf : ChainMap F) (hg : ChainMap G)
    (ha : ∀ j x, aug (F j x) = aug (G j x)) :
    precompose g hf = precompose g hg := by
  apply (absoluteCochainsEquiv k).injective
  change readPS (precompose g hf) = readPS (precompose g hg)
  apply Prod.ext <;> apply PowerSeries.ext <;> intro n
  · simp only [readPS, PowerSeries.coeff_mk,precompose_apply]
    change g.val 0 (pImage F n) = g.val 0 (pImage G n)
    have hp := p_forced hf hg ha n
    unfold obs at hp
    rw [expansion,expansion]
    simp [evalPS_apply,hp]
  · simp only [readPS, PowerSeries.coeff_mk,precompose_apply]
    change g.val 1 (hImage F n) = g.val 1 (hImage G n)
    have hp := p_forced hf hg ha n
    have hh := h_forced hf hg ha n
    unfold obs at hp hh
    rw [expansion,expansion,eta_forced hf,eta_forced hg]
    simp [evalPS_apply,hp,hh]

theorem L_read (f : cochains k 0) (j : ℤ) (x : P k) :
    aug (L (readPS f).1 (readPS f).2 j x) = f.val j x := by
  rw [L_aug,write_read]

theorem L_rep (f : AbsoluteH0 k) (j : ℤ) (x : P k) :
    aug (L (absoluteH0Equiv k f).1 (absoluteH0Equiv k f).2 j x) =
      (absRepresentatives k f).val j x := by
  rw [abs_read]; exact L_read _ _ _

theorem yoneda_any_lift (g f : AbsoluteH0 k) (hf : ChainMap F)
    (ha : ∀ j x, aug (F j x) = (absRepresentatives k f).val j x) :
    yoneda g f = (absRepresentatives k).symm (precompose (absRepresentatives k g) hf) := by
  unfold yoneda cochainProduct
  exact congrArg (absRepresentatives k).symm
    (precompose_independent _ _ hf (fun j x => (L_read (absRepresentatives k f) j x).trans (ha j x).symm))

#print axioms eta_forced
#print axioms precompose_independent
#print axioms yoneda_any_lift
end HigherReconstruction.AbsoluteFixture
