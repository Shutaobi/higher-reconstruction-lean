import HigherReconstruction.PeifferLiteralTaylorTripleExpansion31

/-! Thin evaluation of the original coefficient in a generic field-linear
word space, before introducing the concrete Corner path. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarVariation
variable {k J Q : Type*} [Field k] [AddCommGroup Q] [Module k Q]

theorem literal_taylor_triple_word_read31
    (F : Words k J →ₗ[k] Q) (m : List J → Letters k J)
    (x y z : Letters k J) :
    (x.sum (fun a r => r • y.sum (fun b s => s • z.sum (fun c t =>
        t • F (letter (m [a,b,c])))))) =
      F (letter (taylor m (letter x * letter y * letter z))) := by
  let L : Words k J →ₗ[k] Q := F.comp (letter.comp (taylor m))
  simpa only [L, LinearMap.comp_apply, taylor_word] using
    (literal_word_triple_read_sum31 L x y z).symm

#print axioms literal_taylor_triple_word_read31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
