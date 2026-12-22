import HigherReconstruction.DiagonalKellerNativeHochBarSidePairCut21
import HigherReconstruction.DiagonalKellerLiteralWalkRawPurePairRows21

/-! The ordinal alignment for the two actual pure-pair lists.
Projection of the typed occurrence list is 0,…,length-2 in order.
The original raw prefix/full scans have that same number of proper
following slots, without deleting any equal or zero coefficient. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower

universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y b c : S} {r n : ℤ}

theorem nativeKellerSidePairSites_rank21 (s : NativeHochShape31 S x y) :
    (nativeKellerSidePairSites21 s).map nativeKellerSidePairRank21 =
      List.range (nativeHochLength31 s-1) := by
  induction s with
  | nil => rfl
  | @cons a b p s ih =>
    cases s with
    | nil => rfl
    | cons j t =>
      change 0 :: ((nativeKellerSidePairSites21 (.cons j t)).map
          (NativeKellerSidePairSite21.tail (z:=b) p)).map nativeKellerSidePairRank21 =
        List.range (nativeHochLength31 t+1+1-1)
      have hN : nativeHochLength31 t+1+1-1=(nativeHochLength31 t+1-1)+1 := by omega
      rw [hN,List.range_succ_eq_map,List.map_map]
      have h := congrArg (List.map Nat.succ) ih
      rw [List.map_map] at h
      exact congrArg (List.cons 0) h

theorem rawKellerWalkPrefixPurePairRows_length21 (f : TermsAt L r)
    (w : Walk L y c) (u : Walk L x y) :
    ∀ (v : Walk L c b) (h : v.deg+w.deg+u.deg+r+1=n),
      (rawKellerWalkPrefixPurePairRows21 f v w u h).length =
        nativeHochLength31 (nativeHochShapeOf31 w)-1 := by
  induction w with
  | nil =>
    intro v h
    rfl
  | cons a w ih =>
    intro v h
    cases w with
    | nil => rfl
    | cons a' w =>
      calc
        _ = (nativeHochLength31 (nativeHochShapeOf31 w)+1-1)+1 := by
          rw [rawKellerWalkPrefixPurePairRows_cons_cons21,List.length_cons,ih]
          rfl
        _ = _ := by
          change (nativeHochLength31 (nativeHochShapeOf31 w)+1-1)+1 =
            nativeHochLength31 (nativeHochShapeOf31 w)+1+1-1
          omega

theorem rawKellerWalkPurePairRows_length21 (f : TermsAt L r) (u : Walk L x c) :
    ∀ (v : Walk L c b) (h : v.deg+u.deg+r+1=n),
      (rawKellerWalkPurePairRows21 f v u h).length =
        nativeHochLength31 (nativeHochShapeOf31 u)-1 := by
  induction u with
  | nil =>
    intro v h
    rfl
  | cons a u ih =>
    intro v h
    cases u with
    | nil => rfl
    | cons a' u =>
      calc
        _ = (nativeHochLength31 (nativeHochShapeOf31 u)+1-1)+1 := by
          rw [rawKellerWalkPurePairRows_cons_cons21,List.length_cons,ih]
          rfl
        _ = _ := by
          change (nativeHochLength31 (nativeHochShapeOf31 u)+1-1)+1 =
            nativeHochLength31 (nativeHochShapeOf31 u)+1+1-1
          omega

#print axioms nativeKellerSidePairSites_rank21
#print axioms rawKellerWalkPrefixPurePairRows_length21
#print axioms rawKellerWalkPurePairRows_length21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
