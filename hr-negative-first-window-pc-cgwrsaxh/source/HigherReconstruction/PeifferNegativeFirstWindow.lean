import HigherReconstruction.D5GeoKernelBar
import HigherReconstruction.PeifferFullBoth

/-!
The geometric odd coefficient and the literal good first window read
the same H⁻¹ class of each word-cycle of the original h-adjoined algebra.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.BarRead
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic
open PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
universe u

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

set_option maxHeartbeats 850000
set_option maxRecDepth 7600
set_option synthInstance.maxHeartbeats 125000

theorem negative_eq_fullHminus : negative W = fullHminus W := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨w,rfl⟩ := representatives W x
  let z : W.cutModel.rawZ (-1) := W.cutModel.zMinus.symm (W.fromWords.cycles w)
  let q : W.cutModel.rawH (-1) := (W.cutModel.win.Bd (-1)).mkQ z
  have hc : W.hMinusInWords q = W.words.fragment.classOf w := by
    calc
      _ = W.cutHminus.symm (W.cutModel.fragment.classOf (W.cutModel.zMinus z)) :=
        congrArg W.cutHminus.symm (W.cutModel.hMinusCoord_mk z)
      _ = W.cutHminus.symm (W.cutModel.fragment.classOf (W.fromWords.cycles w)) :=
        congrArg (fun y => W.cutHminus.symm (W.cutModel.fragment.classOf y))
          (W.cutModel.zMinus.apply_symm_apply (W.fromWords.cycles w))
      _ = W.cutHminus.symm (W.cutHminus (W.words.fragment.classOf w)) :=
        congrArg W.cutHminus.symm (W.fromWords.onHminus_class w).symm
      _ = _ := W.cutHminus.symm_apply_apply _
  have hword : W.words.fragment.identify (W.hMinusInWords q) =
      W.words.fragment.projectCycles w :=
    (congrArg W.words.fragment.identify hc).trans
      (Subtype.ext (W.words.fragment.identify_val w))
  have hz : Windows.cycles W.cutModel (Windows.signedInternal W) (-1) z = word W w := by
    apply Subtype.ext
    rfl
  have hraw : Windows.raw W.cutModel (Windows.signedInternal W) (-1) q =
      cls (full W) (-1) (word W w) :=
    (Windows.raw_mk W.cutModel (Windows.signedInternal W) z).trans
      (congrArg (fun y : Cy (full W) (-1) => cls (full W) (-1) y) hz)
  exact (negative_mk W w).trans
    (hraw.symm.trans ((fullHminus_raw W q).symm.trans (congrArg (fullHminus W) hword)))

theorem negative_to_first_window (x : LinearMap.ker (balanced W).bd) :
    (full W).windowEquiv (le_refl (-1)) (by decide : (-1:ℤ) ≤ 0) (negative W x) =
      windowHminus W x := by
  have hn : negative W x = fullHminus W x :=
    DFunLike.congr_fun (negative_eq_fullHminus W) x
  exact (congrArg ((full W).windowEquiv (le_refl (-1)) (by decide : (-1:ℤ) ≤ 0)) hn).trans
    (fullHminus_natural W x)

#print axioms negative_eq_fullHminus
#print axioms negative_to_first_window
end HigherReconstruction.D5Contact.Formal.Geometry.BarRead
