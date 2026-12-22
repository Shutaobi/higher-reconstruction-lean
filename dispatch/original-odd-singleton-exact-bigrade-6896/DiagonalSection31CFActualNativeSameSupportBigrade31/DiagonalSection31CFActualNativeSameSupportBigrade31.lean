import HigherReconstruction.OddRoofSlice

/-! The native exterior change only sees the exterior labels, and
the internal change on a homogeneous support is the degree and
length formula from the original Slice. The arithmetic is independent
of how the actual even and odd output periods are represented. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]


theorem printedCFNativeSameSupportExt31 (P : Palette k I)
    {w v : List (P.S × ℤ)} {x y : P.S × ℤ}
    (hword : w.map Prod.fst = v.map Prod.fst) (hout : x.1 = y.1) :
    changeExt P w x = changeExt P v y := by
  have hdeg : degree (exterior P) w = degree (exterior P) v := by
    simpa only [degree,List.map_map,Function.comp_def,exterior] using
      congrArg (degree (fun a : P.S => (P.size a:ℤ))) hword
  rw [changeExt,changeExt,hdeg]
  change (P.size x.1:ℤ) - degree (exterior P) v =
    (P.size y.1:ℤ) - degree (exterior P) v
  rw [hout]

#print axioms printedCFNativeSameSupportExt31
end HigherReconstruction.OddRoof.Taylor
