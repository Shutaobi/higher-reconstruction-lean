import HigherReconstruction.DiagonalBRTVCWFreeLineBarAppend31
import HigherReconstruction.DiagonalBRTVCWFreeLineBarRightIndices31

/-! Evaluate h d and d h of the actual normalized exterior coface on
the same original free-line packed word. The four terms below are its
literal front action, earlier merges, last merge, and original value. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31

open scoped BigOperators
open FreeLineContraction31 (freeLine)
open GenericRaw (RowAt eps)
open GenericTensorDescend (coface coface_pure)
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
variable {N : Coh R}
local notation "snocR" => (@Fin.snoc _ (fun _ => R))
local notation "initR" => (@Fin.init _ (fun _ => R))

theorem coface_pack_last31 {M : Coh R} (p t : ℕ) (g : RowAt k M N p t)
    (w : Fin (p+1) → R) (x : stage k M 0) :
    coface k R M (N:=N) p t g (GenericRaw.pack k M (p+1) w x) =
      -(StalkStages.acts k N t (w 0) (g (GenericRaw.pack k M p (Fin.tail w) x))) +
      (∑ i : Fin p, eps k i.val • g (GenericRaw.pack k M p (GenericRaw.merge p i w) x)) +
      eps k p • g (GenericRaw.pack k M p (initR w) (action k M (w (Fin.last p)) x)) := by
  rw [coface_pure]
  change -(StalkStages.acts k N t (w 0) (g (GenericRaw.pack k M p (Fin.tail w) x))) +
      (∑ i : Fin p, eps k i.val • g (GenericRaw.pack k M p (GenericRaw.merge p i w) x)) +
      eps k p • g (GenericRaw.actedWord k M p w x) = _
  rw [actedWord_pack_init31]

variable (p t : ℕ) (g : RowAt k (freeLine R) N (p+1) t)
    (w : Fin (p+1) → R) (x : stage k (freeLine R) 0)

def barFront31 : stage k N t :=
  StalkStages.acts k N t (w 0)
    (g (GenericRaw.pack k (freeLine R) (p+1) (snocR (Fin.tail w) (show R from x)) (show stage k (freeLine R) 0 from (1 : R))))

def barMiddle31 (i : Fin p) : stage k N t :=
  g (GenericRaw.pack k (freeLine R) (p+1) (snocR (GenericRaw.merge p i w) (show R from x)) (show stage k (freeLine R) 0 from (1 : R)))

def barJoin31 : stage k N t :=
  g (GenericRaw.pack k (freeLine R) (p+1) (snocR (initR w) (w (Fin.last p) * (show R from x))) (show stage k (freeLine R) 0 from (1 : R)))

theorem coface_contract_pack31 :
    coface k R (freeLine R) (N:=N) p t (rightContract31 k R p t g) (GenericRaw.pack k (freeLine R) (p+1) w x) =
      eps k p • (-(barFront31 k R p t g w x) +
        (∑ i : Fin p, eps k i.val • barMiddle31 k R p t g w x i) +
        eps k p • barJoin31 k R p t g w x) := by
  rw [coface_pack_last31]
  simp only [rightContract_pack31, map_smul]
  have hs :
      (∑ i : Fin p, eps k i.val • (eps k p • barMiddle31 k R p t g w x i)) =
      ∑ i : Fin p, eps k p • (eps k i.val • barMiddle31 k R p t g w x i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, smul_smul, mul_comm]
  change -(eps k p • barFront31 k R p t g w x) +
      (∑ i : Fin p, eps k i.val • (eps k p • barMiddle31 k R p t g w x i)) +
      eps k p • (eps k p • barJoin31 k R p t g w x) = _
  simpa only [smul_add, smul_neg, Finset.smul_sum, hs]

theorem contract_coface_pack31 :
    rightContract31 k R (p+1) t (coface k R (freeLine R) (N:=N) (p+1) t g) (GenericRaw.pack k (freeLine R) (p+1) w x) =
      eps k (p+1) •
        (-(barFront31 k R p t g w x) +
          ((∑ i : Fin p, eps k i.val • barMiddle31 k R p t g w x i) +
            eps k p • barJoin31 k R p t g w x) +
          eps k (p+1) • g (GenericRaw.pack k (freeLine R) (p+1) w x)) := by
  rw [rightContract_pack31, coface_pack_last31, Fin.sum_univ_castSucc]
  have hx : action k (freeLine R) (show R from x) (show stage k (freeLine R) 0 from (1 : R)) = x := by
    change (show R from x) * 1 = (show R from x)
    exact mul_one _
  have hhead : snocR w (show R from x) 0 = w 0 := by
    rw [snoc_head_tail31 R w, Fin.cons_zero]
  have hidx (i : Fin p) : i.castSucc.val = i.val := rfl
  have hlast : (Fin.last p).val = p := rfl
  simp only [hhead, tail_snoc31 R, hidx, merge_snoc_early31 R, hlast, merge_snoc_last31 R,
    Fin.init_snoc, Fin.snoc_last, hx, barFront31, barMiddle31, barJoin31]

#print axioms coface_pack_last31
#print axioms coface_contract_pack31
#print axioms contract_coface_pack31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31
end
