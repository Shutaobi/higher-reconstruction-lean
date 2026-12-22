import HigherReconstruction.DiagonalBRTVNativeProjectiveAcyclicDescentFrame31
import HigherReconstruction.DiagonalBRTVNativeProjectiveAcyclicNullRow31

/-! The original downward recursion is indexed by distance from the
actual upper bound. Successor states remember the identical adjacent
homotopy map, rather than choosing that map again. -/

noncomputable section

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeProjectiveAcyclicDescent31

open DiagonalTower (Chain Cochain projectiveChainToAcyclic_descendRow31)
open DiagonalEnriched (Acyclic)

universe u

variable {R : Type u} [CommRing R] {P : BoundedCoh R} {C : Cochain.{u, u} R}
variable (f : Chain P.cochain C) (hC : Acyclic C)
  (hp : ∀ i, Module.Projective R (P.cochain.X i))

def lowerCell31 (n : ℤ) (above : Cell31 f (n + 1)) : Cell31 f n :=
  let lift := projectiveChainToAcyclic_descendRow31 f hC n (hp (n + 1))
    above.current above.successor above.row
  { current := Classical.choose lift
    successor := above.current
    row := Classical.choose_spec lift }

theorem lowerCell_successor31 (n : ℤ) (above : Cell31 f (n + 1)) :
    (lowerCell31 f hC hp n above).successor = above.current := rfl

def descendingCells31 : (m : ℕ) → Cell31 f (rowIndex31 P.upper m) :=
  Nat.rec (motive := fun m => Cell31 f (rowIndex31 P.upper m))
    (reindexCell31 f (rowIndex_zero31 P.upper).symm (topCell31 f))
    (fun m above => lowerCell31 f hC hp (rowIndex31 P.upper (m + 1))
      (reindexCell31 f (rowIndex_succ31 P.upper m).symm above))

theorem descendingCells_succ_successor31 (m : ℕ) :
    (descendingCells31 f hC hp (m + 1)).successor =
      (reindexCell31 f (rowIndex_succ31 P.upper m).symm
        (descendingCells31 f hC hp m)).current := rfl

def descendingCellAt31 {n : ℤ} (hn : n ≤ P.upper) : Cell31 f n :=
  reindexCell31 f (rowIndex_atDistance31 hn)
    (descendingCells31 f hC hp (P.upper - n).toNat)

theorem descendingCellAt_current_zeroOfBelow31 {n : ℤ} (hn : n ≤ P.upper)
    (hlo : n + 1 < P.lower) :
    (descendingCellAt31 f hC hp hn).current = 0 :=
  offSourceHom_zero31 (P := P) (C := C) n (Or.inl hlo) _

#print axioms lowerCell_successor31
#print axioms descendingCells31
#print axioms descendingCells_succ_successor31
#print axioms descendingCellAt_current_zeroOfBelow31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeProjectiveAcyclicDescent31
end
