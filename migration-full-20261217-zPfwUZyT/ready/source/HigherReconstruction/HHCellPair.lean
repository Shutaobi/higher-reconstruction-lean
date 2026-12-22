import HigherReconstruction.HHPrimitivePairRank
import HigherReconstruction.HHCellFiniteness

/-!
# §4.4: paired resolution finiteness without a matrix-finiteness input

The simple index already carries finite-dimensional right modules.
This lemma applies to every independent family of resolutions and
every degree.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.HHBarMap HigherReconstruction.HHArityCone
universe u
variable {k R A Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  {M : Model k A R} {P : DGSide M Q}

theorem finite_pairLinear [IsNoetherianRing R] (L : Resolutions P)
    (hq : HHSemi.Presents P)
    (fg : ∀ i : ℤ, i < 0 → Module.Finite R (hq.Graded i)) (p : ℤ) :
    ∀ i, FiniteDimensional k (pairLinear L i p) :=
  fun i => HHCells.finite_right hq fg (L i.1) (rightAct k R i.2.carrier) p

end HigherReconstruction.HHPrimitive
