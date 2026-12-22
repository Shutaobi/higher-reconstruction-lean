import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedInternalFaces21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOutputD21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedLeftExterior21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightExterior21

/-! Independent candidate for the differential of the literal mixed
Hom product: the actual output d_P, the signed exterior terms, and
the ordered finite sum of internal faces. It is not defined by
transport of the native graph Hochschild differential. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

def nativeKellerMixedIndependentD21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q) :
    NativeGraphKellerLiteralHomProduct21 F (q+1) :=
  fun b a I => nativeKellerMixedOutputD21 F q C b a I + nativeKellerMixedLeftOuterD21 F q C b a I +
    nativeKellerMixedInternalHomBoundary21 F q C b a I + nativeKellerMixedRightOuterD21 F q C b a I

theorem nativeKellerMixedIndependentD_read21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q)
    {b : T} {a : S} (I : NativeGraphKellerIndex21 b a) (x : NativeGraphKellerCellInput21 F I) :
    nativeKellerMixedIndependentD21 F q C b a I x =
      nativeKellerMixedOutputD21 F q C b a I x + nativeKellerMixedLeftOuterD21 F q C b a I x +
      nativeKellerMixedInternalHomBoundary21 F q C b a I x + nativeKellerMixedRightOuterD21 F q C b a I x := by
  simp only [nativeKellerMixedIndependentD21,LinearMap.add_apply]

#print axioms nativeKellerMixedIndependentD_read21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
