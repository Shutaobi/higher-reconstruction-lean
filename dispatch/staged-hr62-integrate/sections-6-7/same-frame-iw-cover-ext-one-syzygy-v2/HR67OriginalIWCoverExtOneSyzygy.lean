import HigherReconstruction.HR67IWCoverExtOneStableGeneric
import HigherReconstruction.GVKernel

/-! The Ext¹(M, ΩM) presentation for the original matrix-factorization
cover of M. Use its stated dual exactness, its actual syzygy and the
literal quotient projections. The quotient calculation is elaborated
at an arbitrary typed slice before this specialization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u

variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
  (U : Frame F M)

def nativeIWCoverExtOneSyzygyEquiv :
    Stable R U.syz ≃ₗ[R] Through.HomCoker U.syz U.cover.i :=
  nativeIWCokerExtOneStableEquiv
    (e := (U.cover : Slice R U.syz (Fin n → R) M)) U.dual.dual_left

theorem nativeIWCoverExtOneSyzygyEquiv_mk (a : Module.End R U.syz) :
    (nativeIWCoverExtOneSyzygyEquiv U).toEquiv.toFun (Ideal.Quotient.mk (freeIdeal R U.syz) a) =
      (LinearMap.range (Through.restrict U.syz U.cover.i)).mkQ a :=
  nativeIWCokerExtOneStableEquiv_mk
    (e := (U.cover : Slice R U.syz (Fin n → R) M)) U.dual.dual_left a

#print axioms nativeIWCoverExtOneSyzygyEquiv
#print axioms nativeIWCoverExtOneSyzygyEquiv_mk
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
