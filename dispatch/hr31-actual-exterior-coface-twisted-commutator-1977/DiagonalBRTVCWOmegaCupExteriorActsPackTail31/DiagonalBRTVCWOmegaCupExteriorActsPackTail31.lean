import HigherReconstruction.DiagonalBRTVSYStalkGenericRaw

/-! The actual twisted Ω action on a packed world of t raw letters
is exactly the alternating right tail of the normalized coface.
This provides the face grouping at the interface of two cup
factors, where the intermediate output lives in Ω^t and not in M. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (insert merge actedWord eps eps_zero eps_succ)
open scoped TensorProduct BigOperators
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

theorem acts_packed_coface_tail31 (M : Coh R) (t : ℕ) (a : R) (w : Fin t → R) (x : stage k M 0) :
    StalkStages.acts k M t a (GenericRaw.pack k M t w x) =
      (∑ j : Fin t, eps k j.val • GenericRaw.pack k M t (merge t j (Fin.cons a w)) x) +
        eps k t • actedWord k M t (Fin.cons a w) x := by
  induction t generalizing a with
  | zero =>
    simp [GenericRaw.pack,GenericRaw.actedWord,StalkStages.acts,eps_zero]
  | succ n ih =>
    let L := insert k M n a
    let y := GenericRaw.pack k M n (Fin.tail w) x
    have hf : GenericRaw.pack k M (n+1) (merge (n+1) 0 (Fin.cons a w)) x =
        insert k M n (a*w 0) y := by
      rw [GenericRaw.merge_zero_cons,GenericRaw.pack_cons]
    have hsum :
        (∑ j : Fin n, eps k j.succ.val • GenericRaw.pack k M (n+1) (merge (n+1) j.succ (Fin.cons a w)) x) =
        -(L (∑ j : Fin n, eps k j.val • GenericRaw.pack k M n (merge n j w) x)) := by
      calc
        _ = ∑ j : Fin n, -(L (eps k j.val • GenericRaw.pack k M n (merge n j w) x)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Fin.val_succ,eps_succ,GenericRaw.merge_succ_cons,GenericRaw.pack_cons,neg_smul,map_smul]
        _ = _ := by rw [Finset.sum_neg_distrib,map_sum]
    have hlast : eps k (n+1) • actedWord k M (n+1) (Fin.cons a w) x =
        -(L (eps k n • actedWord k M n w x)) := by
      rw [GenericRaw.actedWord_cons,eps_succ,neg_smul,map_smul]
    have hw : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
    have ht : StalkStages.acts k M n (w 0) y =
        (∑ j : Fin n, eps k j.val • GenericRaw.pack k M n (merge n j w) x) + eps k n • actedWord k M n w x := by
      rw [← hw]
      exact ih (w 0) (Fin.tail w)
    have ha : StalkStages.acts k M (n+1) a (GenericRaw.pack k M (n+1) w x) =
        insert k M n (a*w 0) y - L (StalkStages.acts k M n (w 0) y) :=
      StalkStages.acts_step k M n a (w 0) y
    rw [ha,ht,map_add,Fin.sum_univ_succ,Fin.val_zero,eps_zero,one_smul,hf,hsum,hlast]
    abel

#print axioms acts_packed_coface_tail31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
