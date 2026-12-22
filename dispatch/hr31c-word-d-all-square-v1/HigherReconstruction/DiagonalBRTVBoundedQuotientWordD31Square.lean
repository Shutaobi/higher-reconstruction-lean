import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31SquareAssembly
import HigherReconstruction.DiagonalBRTVBoundedQuotientMMAllN
import HigherReconstruction.DiagonalBRTVBoundedQuotientDMAllN

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem wordD31_square (q : ℤ) :
    (wordD31 k K (A:=A) (B:=B) (q+1)).comp (wordD31 k K q) = 0 :=
  wordD31_square_of_components k K (A:=A) (B:=B)
    (fun n p => internal_mergeN_anticommute k K A n B p)
    (fun n p => mergeN_square k K A n B p) q

#print axioms wordD31_square
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
