import HigherReconstruction.DiagonalBRTVOriginalUniformGammaPVInclusion31
import HigherReconstruction.DiagonalBRTVRouteIdentZero31

/-! The actual finite-projective-resolution kernel of the exact PV
ordinary arrow is zero in the same original S.coh and has a genuine
identity boundary there. Only the already chosen objectwise Gamma
match for this actual kernel is used; this does not identify the
kernel with the represented cone of the S.coh alpha arrow. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open CategoryTheory
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV
open PointRecovery PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
open BoundedCoh BoundedQuotient SYStalk.StalkBounded
open DiagonalClasses (cycles cls exacts)
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (D : Common E M K m)
set_option maxRecDepth 4700
attribute [local instance] Common.add Common.mod Common.finite
variable {J : Type} [Fintype J] {w : P k J} {b : J → P k J}
variable (s : Fibre k R w) (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
variable (hb : DiagonalMixed.Splits w b)

abbrev actualOriginalPVKernelCoh31 : Coh R :=
  ordinaryKernelCoh31 (s.comparison h hb) (selectedComparisonKernelFinite31 k s h hb)

theorem actualOriginalPVKernel_ident_zero31 (hw : w ≠ 0) :
    D.comparison.singular.model.dg.ident
      (D.comparison.singular.coh.atModule (actualOriginalPVKernelCoh31 s h hb)) = 0 := by
  let V := actualOriginalPVKernelCoh31 s h hb
  let Y := D.free.sg
  let a := D.free.Γ V.M
  have hΓ : Y.G.one a = 0 :=
    selectedHighActualGammaKernel_zero31 s h hb D.free.image
      D.free.shifts D.free.cones D.free.free hw
  have hY : Y.enhancement.dg.ident a = 0 := by
    apply (Y.B.zeroClass a a).injective
    rw [map_zero]
    apply Subtype.ext
    change (Y.B.zeroClass a a (Y.B.chain.table.ident a)).val = 0
    exact (Y.B.unitClass a).trans hΓ
  have hS := (D.comparison.includeΓ.ident_zero_iff31 a).mp hY
  obtain ⟨p⟩ := D.comparison.module V
  exact p.ident_zero_iff31.mp hS

theorem actualOriginalPVKernel_epsilon31 (hw : w ≠ 0) :
    let T := D.comparison.singular.model.dg
    let X := D.comparison.singular.coh.atModule (actualOriginalPVKernelCoh31 s h hb)
    ∃ v : (T.hom X X).X (-1), (T.hom X X).d (-1) v = T.id X := by
  let T := D.comparison.singular.model.dg
  let X := D.comparison.singular.coh.atModule (actualOriginalPVKernelCoh31 s h hb)
  let H := T.hom X X
  let z : cycles H 0 := ⟨T.id X,T.closed X⟩
  have e : cls H 0 z = 0 := D.actualOriginalPVKernel_ident_zero31 s h hb hw
  have hz : z ∈ exacts H 0 := (Submodule.Quotient.mk_eq_zero (exacts H 0)).mp e
  let x : H.X ((-1:ℤ)+1) := T.id X
  have hx : x ∈ DiagonalEnriched.boundaries H ((-1:ℤ)+1) := hz
  exact (DiagonalEnriched.boundary_at (D:=H) (n:=(-1:ℤ)) x).mp hx

#print axioms actualOriginalPVKernel_ident_zero31
#print axioms actualOriginalPVKernel_epsilon31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
