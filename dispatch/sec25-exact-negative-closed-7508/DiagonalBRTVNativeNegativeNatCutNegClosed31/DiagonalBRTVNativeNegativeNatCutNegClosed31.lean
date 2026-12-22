import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutNegRead31
import HigherReconstruction.DiagonalBRTVNativeSparseChainNullRow31

/-! The active row of an actual cut-chain into a one-slot target
annihilates the specified preceding original periodic map. All casts
occur along the single successor equality of the two native degrees. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeNegativeNatChain_appCast31 (V : ActualNativeNegativeNatRows31 R)
    (Y : BoundedCoh R) (g : Chain (actualNativeNegativeNatCochain31 V) Y.cochain)
    {i i' : ℤ} (e : i = i') (x : (actualNativeNegativeNatTerm31 V i).M) :
    g.app i' (actualNativeNegativeCohCast31 (congrArg (actualNativeNegativeNatTerm31 V) e) x) =
      castComponent Y e (g.app i x) := by
  cases e
  rfl

variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ) (C : ActualNativeNegativeNatCap31 T n)
variable (Y : BoundedCoh R) (g : Chain (actualNativeNegativeNatCutBounded31 T n C).cochain Y.cochain)

theorem actualNativeNegativeNatCutNegClosed31 (j : ℕ) (h : j+1 < n)
    (hY : Subsingleton (Y.cochain.X (Int.negSucc (j+1)))) (x : (T.term (j+1+1)).M) :
    g.app (Int.negSucc j)
      (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutNegIn31 T n C j (by omega)).symm
        (T.d (j+1) x)) = 0 := by
  let V := actualNativeNegativeNatCutRows31 T n C
  let e := actualNativeNegativeNat_index_succ31 j
  let e' := congrArg (actualNativeNegativeNatTerm31 V) e
  let p := actualNativeNegativeNatCutNegIn31 T n C (j+1) h
  let q := actualNativeNegativeNatCutNegIn31 T n C j (by omega)
  let d := actualNativeNegativeNatCutNegOut31 T n C (j+1) h
  let y := actualNativeNegativeCohCast31 p.symm x
  let z := actualNativeNegativeNatD31 V (Int.negSucc (j+1)) y
  have hz : actualNativeNegativeCohCast31 d z = T.d (j+1) x :=
    (actualNativeNegativeNatCutNegD_read31 T n C (j+1) h y).trans
      (congrArg (T.d (j+1)) (actualNativeNegativeCohCast_loop31 p.symm x))
  have hEq : actualNativeNegativeCohCast31 q.symm (T.d (j+1) x) =
      actualNativeNegativeCohCast31 e' z := by
    apply actualNativeNegativeCohCast_injective31 q
    exact (actualNativeNegativeCohCast_loop31 q.symm (T.d (j+1) x)).trans
      (hz.symm.trans (actualNativeNegativeCohCast_trans31 e' q z).symm)
  have hg : g.app (Int.negSucc (j+1)+1) z = 0 := by
    have h0 : g.app (Int.negSucc (j+1)) y = 0 := @Subsingleton.elim _ hY _ _
    exact (g.comm (Int.negSucc (j+1)) y).symm.trans
      ((congrArg (Y.cochain.d (Int.negSucc (j+1))) h0).trans (map_zero _))
  change g.app (Int.negSucc j) (actualNativeNegativeCohCast31 q.symm (T.d (j+1) x)) = 0
  rw [hEq]
  exact (actualNativeNegativeNatChain_appCast31 V Y g e z).trans
    ((congrArg (castComponent Y e) hg).trans (map_zero _))

#print axioms actualNativeNegativeNatChain_appCast31
#print axioms actualNativeNegativeNatCutNegClosed31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
