import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorZeroStage31
import HigherReconstruction.DiagonalBRTVSYStalkStageAction

/-! The genuine twisted target action commutator for the degree-zero
cut under arbitrary literal target prefixes. At each prefix only
the actual first multiplication cancels; the remaining twisted
action changes the sign. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert eps eps_zero eps_succ)
open GenericTensorDescend (coface)
open scoped TensorProduct
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R} {t : ℕ}

theorem prefixZero_commutator31 (g : RowAt k M N 0 t) (n : ℕ) (a : R) :
    (prefixZeroMap31 k g n).comp (StalkStages.acts k M n a) -
      (StalkStages.acts k N (t+n) a).comp (prefixZeroMap31 k g n) =
    eps k n • (prefixRow31 k (coface k R M 0 t g) n).comp
      ((arityCast31 k M (Nat.add_comm n 1)).comp (insert k M n a)) := by
  induction n generalizing a with
  | zero =>
    apply LinearMap.ext
    intro x
    change g (StalkStages.acts k M 0 a x) - StalkStages.acts k N t a (g x) =
      eps k 0 • coface k R M 0 t g (insert k M 0 a x)
    rw [eps_zero,one_smul,coface_zero_stage_apply31]
  | succ n ih =>
    refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M n) ?_
    intro c y
    obtain ⟨b, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective c
    let co := coface k R M 0 t g
    have hm : StalkStages.acts k M (n+1) a (insert k M n b y) =
        insert k M n (a*b) y - insert k M n a (StalkStages.acts k M n b y) :=
      StalkStages.acts_step k M n a b y
    have hn : StalkStages.acts k N ((t+n)+1) a (insert k N (t+n) b (prefixZeroMap31 k g n y)) =
        insert k N (t+n) (a*b) (prefixZeroMap31 k g n y) -
          insert k N (t+n) a (StalkStages.acts k N (t+n) b (prefixZeroMap31 k g n y)) :=
      StalkStages.acts_step k N (t+n) a b (prefixZeroMap31 k g n y)
    have hc : arityCast31 k M (Nat.add_comm (n+1) 1) (insert k M (n+1) a (insert k M n b y)) =
        insert k M (1+n) a (arityCast31 k M (Nat.add_comm n 1) (insert k M n b y)) :=
      arityCast_insert31 k M (Nat.add_comm n 1) a (insert k M n b y)
    have hi : prefixZeroMap31 k g n (StalkStages.acts k M n b y) -
        StalkStages.acts k N (t+n) b (prefixZeroMap31 k g n y) =
        eps k n • prefixRow31 k co n (arityCast31 k M (Nat.add_comm n 1) (insert k M n b y)) :=
      LinearMap.congr_fun (ih b) y
    have hx :
        prefixZeroMap31 k g (n+1) (StalkStages.acts k M (n+1) a (insert k M n b y)) -
          StalkStages.acts k N ((t+n)+1) a (prefixZeroMap31 k g (n+1) (insert k M n b y)) =
        -(insert k N (t+n) a (prefixZeroMap31 k g n (StalkStages.acts k M n b y) -
          StalkStages.acts k N (t+n) b (prefixZeroMap31 k g n y))) := by
      rw [hm,prefixZeroMap_insert31,hn]
      simp only [map_sub,prefixZeroMap_insert31]
      abel
    change prefixZeroMap31 k g (n+1) (StalkStages.acts k M (n+1) a (insert k M n b y)) -
        StalkStages.acts k N ((t+n)+1) a (prefixZeroMap31 k g (n+1) (insert k M n b y)) =
      eps k (n+1) • prefixRow31 k co (n+1)
        (arityCast31 k M (Nat.add_comm (n+1) 1) (insert k M (n+1) a (insert k M n b y)))
    rw [hx,hi,hc,prefixRow_insert31,eps_succ,map_smul,neg_smul]

#print axioms prefixZero_commutator31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
