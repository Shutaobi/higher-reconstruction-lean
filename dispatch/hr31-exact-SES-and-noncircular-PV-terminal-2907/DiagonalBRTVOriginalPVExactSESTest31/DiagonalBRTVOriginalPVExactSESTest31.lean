import HigherReconstruction.DiagonalBRTVOriginalPVKernelEpsilon31
import HigherReconstruction.DiagonalBRTVTest
import HigherReconstruction.DiagonalBRTVOriginalProjectionCycleSection31
import HigherReconstruction.DiagonalBRTVOriginalFreeLineFactorThrough31

/-! Build the actual original S Yoneda test for the exact finite-module
SES ker(alpha) -> cok(d1) -> residue.  Both arrows are exactly the
original S.coh classes. The tested composition has a computed
null-homotopy using the independently contracted kernel. Representability
of this specific test is kept separate. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open CategoryTheory
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV
open PointRecovery PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
open DiagonalClasses (exacts)
open DiagonalEnriched (boundaries boundary_at)
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (D : Common E M K m)
set_option maxRecDepth 4700
variable {J : Type} [Fintype J] {w : P k J} {b : J → P k J}
variable (s : Fibre k R w) (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
variable (hb : DiagonalMixed.Splits w b)

local notation "T" => D.comparison.singular.model.dg
local notation "Qₖ" => actualOriginalPVKernelCoh31 s h hb
local notation "Q꜀" => s.cokernel (point hb)
local notation "Qᵣ" => Coh.residue R

def actualOriginalPVKernelInclusionR31 : (Qₖ).M →ₗ[R] (Q꜀).M :=
  (LinearMap.ker (s.comparison h hb)).subtype

set_option linter.unusedSectionVars false in
theorem actualOriginalPVShortExact31 :
    Function.Injective (actualOriginalPVKernelInclusionR31 s h hb) ∧
    Function.Surjective (s.comparison h hb) ∧
    ∀ x : (Q꜀).M, s.comparison h hb x = 0 ↔ ∃ z : (Qₖ).M, actualOriginalPVKernelInclusionR31 s h hb z = x := by
  refine ⟨Subtype.val_injective, s.comparison_onto h hb, ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact y.property

def actualOriginalPVKernelInclusionCycle31 :
    (T).ZMap (D.comparison.singular.coh.atModule Qₖ) (D.comparison.singular.coh.atModule Q꜀) 0 :=
  originalProjectionCycle31 D.comparison.singular (M:=Qₖ) (N:=Q꜀)
    (actualOriginalPVKernelInclusionR31 s h hb)

def actualOriginalPVAlphaCycle31 :
    (T).ZMap (D.comparison.singular.coh.atModule Q꜀) (D.comparison.singular.coh.atModule Qᵣ) 0 :=
  originalProjectionCycle31 D.comparison.singular (M:=Q꜀) (N:=Qᵣ) (s.comparison h hb)

theorem actualOriginalPVKernelInclusion_boundary31 (hw : w ≠ 0) :
    let H := (T).hom (D.comparison.singular.coh.atModule Qₖ) (D.comparison.singular.coh.atModule Q꜀)
    ∃ z : H.X (-1), H.d (-1) z = (D.actualOriginalPVKernelInclusionCycle31 s h hb).val := by
  let A := D.comparison.singular.coh.atModule Qₖ
  let B := D.comparison.singular.coh.atModule Q꜀
  let H := (T).hom A B
  let i := D.actualOriginalPVKernelInclusionCycle31 s h hb
  have hzero : Table.degreeZero i = 0 :=
    (originalProjectionCycle_cls31 D.comparison.singular (M:=Qₖ) (N:=Q꜀)
      (actualOriginalPVKernelInclusionR31 s h hb)).trans
      ((T).hzero_from_identZero31 (D.actualOriginalPVKernel_ident_zero31 s h hb hw) _)
  have hi : i ∈ exacts H 0 := (Submodule.Quotient.mk_eq_zero (exacts H 0)).mp hzero
  let v : H.X ((-1:ℤ)+1) := i.val
  have hv : v ∈ boundaries H ((-1:ℤ)+1) := hi
  exact (boundary_at (D:=H) (n:=(-1:ℤ)) v).mp hv

def actualOriginalPVSESTest31 (hw : w ≠ 0) :
    (T).Test (D.comparison.singular.coh.atModule Qₖ) (D.comparison.singular.coh.atModule Q꜀)
      (D.comparison.singular.coh.atModule Qᵣ) := by
  let f := D.actualOriginalPVKernelInclusionCycle31 s h hb
  let i := D.actualOriginalPVAlphaCycle31 s h hb
  let u := Classical.choose (D.actualOriginalPVKernelInclusion_boundary31 s h hb hw)
  have hu := Classical.choose_spec (D.actualOriginalPVKernelInclusion_boundary31 s h hb hw)
  refine ⟨f,i,(T).m (zero_add (-1 : ℤ)) i.val u,?_⟩
  have hi : ((T).hom (D.comparison.singular.coh.atModule Q꜀)
      (D.comparison.singular.coh.atModule Qᵣ)).d 0 i.val = 0 := i.property
  rw [(T).leibniz,hi,map_zero,LinearMap.zero_apply,zero_add,hu]
  rfl

theorem actualOriginalPVSESTest31_inclusion (hw : w ≠ 0) :
    (D.actualOriginalPVSESTest31 s h hb hw).f = D.actualOriginalPVKernelInclusionCycle31 s h hb := rfl

theorem actualOriginalPVSESTest31_alpha (hw : w ≠ 0) :
    (D.actualOriginalPVSESTest31 s h hb hw).i = D.actualOriginalPVAlphaCycle31 s h hb := rfl

#print axioms actualOriginalPVShortExact31
#print axioms actualOriginalPVKernelInclusion_boundary31
#print axioms actualOriginalPVSESTest31
#print axioms actualOriginalPVSESTest31_inclusion
#print axioms actualOriginalPVSESTest31_alpha
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
