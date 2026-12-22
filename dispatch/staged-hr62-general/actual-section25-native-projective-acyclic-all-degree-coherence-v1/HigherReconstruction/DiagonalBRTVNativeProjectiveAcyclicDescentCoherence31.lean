import HigherReconstruction.DiagonalBRTVNativeProjectiveAcyclicDescentRows31

/-! Coherence of adjacent rows on the original integer degrees. Equality
certificates are transported before taking either linear coordinate. -/

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeProjectiveAcyclicDescent31

open DiagonalTower (Chain Cochain)
open DiagonalEnriched (Acyclic)

universe u

variable {R : Type u} [CommRing R] {P : BoundedCoh R} {C : Cochain.{u, u} R}
variable (f : Chain P.cochain C)

theorem reindexNatCell_eqOfDistance31 (idx : ℕ → ℤ)
    (cells : (m : ℕ) → Cell31 f (idx m))
    {a b : ℕ} (hd : a = b) {n : ℤ} (ha : idx a = n) (hb : idx b = n) :
    reindexCell31 f ha (cells a) = reindexCell31 f hb (cells b) := by
  cases hd
  rfl

theorem reindexCell_overlap31 {a b n : ℤ} (qa : Cell31 f a) (qb : Cell31 f b)
    (e : b = a + 1) (ea : a = n) (eb : b = n + 1)
    (overlap : qa.successor = (reindexCell31 f e qb).current) :
    (reindexCell31 f ea qa).successor = (reindexCell31 f eb qb).current := by
  cases ea
  exact overlap

variable (hC : Acyclic C) (hp : ∀ i, Module.Projective R (P.cochain.X i))

theorem descendingCellAt_successor_below31 {n : ℤ} (hn : n + 1 ≤ P.upper) :
    (descendingCellAt31 f hC hp (n := n) (by omega)).successor =
      (descendingCellAt31 f hC hp hn).current := by
  let m : ℕ := (P.upper - (n + 1)).toNat
  have hDist : (P.upper - n).toNat = m + 1 := by
    change (P.upper - n).toNat = (P.upper - (n + 1)).toNat + 1
    omega
  have e₁ : rowIndex31 P.upper m = n + 1 := rowIndex_atDistance31 hn
  have e₀ : rowIndex31 P.upper (m + 1) = n := by
    have hIndex := rowIndex_succ31 P.upper m
    omega
  have h₀ : descendingCellAt31 f hC hp (n := n) (by omega) =
      reindexCell31 f e₀ (descendingCells31 f hC hp (m + 1)) := by
    unfold descendingCellAt31
    exact reindexNatCell_eqOfDistance31 f (rowIndex31 P.upper) (descendingCells31 f hC hp)
      hDist (rowIndex_atDistance31 (show n ≤ P.upper by omega)) e₀
  calc
    _ = (reindexCell31 f e₀ (descendingCells31 f hC hp (m + 1))).successor :=
      congrArg (fun q : Cell31 f n => q.successor) h₀
    _ = (reindexCell31 f e₁ (descendingCells31 f hC hp m)).current :=
      reindexCell_overlap31 f (descendingCells31 f hC hp (m + 1))
        (descendingCells31 f hC hp m) (rowIndex_succ31 P.upper m).symm e₀ e₁
        (descendingCells_succ_successor31 f hC hp m)
    _ = _ := rfl

#print axioms reindexNatCell_eqOfDistance31
#print axioms reindexCell_overlap31
#print axioms descendingCellAt_successor_below31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeProjectiveAcyclicDescent31
