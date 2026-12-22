import Mathlib.LinearAlgebra.Quotient.Basic

/-! A small fixed-carrier quotient comparison. Keep heavy concrete
cycle/boundary type aliases out of elaboration of the quotient API. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal

variable {k V W : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

def slotBoundaryQuotientEquiv (P : Submodule k V) (Q : Submodule k W)
    (f : V ≃ₗ[k] W) (h : P.map f.toLinearMap = Q) : (V ⧸ P) ≃ₗ[k] (W ⧸ Q) :=
  Submodule.Quotient.equiv P Q f h

theorem slotBoundaryQuotientEquiv_mk (P : Submodule k V) (Q : Submodule k W)
    (f : V ≃ₗ[k] W) (h : P.map f.toLinearMap = Q) (x : V) :
    slotBoundaryQuotientEquiv P Q f h (P.mkQ x) = Q.mkQ (f x) := rfl

def slotZeroBoundaryQuotientEquiv (P : Submodule k V) (h : P = ⊥)
    (f : V ≃ₗ[k] W) : (V ⧸ P) ≃ₗ[k] W :=
  (P.quotEquivOfEqBot h).trans f

theorem slotZeroBoundaryQuotientEquiv_mk (P : Submodule k V) (h : P = ⊥)
    (f : V ≃ₗ[k] W) (x : V) :
    slotZeroBoundaryQuotientEquiv P h f (P.mkQ x) = f x := rfl

#print axioms slotBoundaryQuotientEquiv_mk
#print axioms slotZeroBoundaryQuotientEquiv_mk
end HigherReconstruction.PCDual.GZ.Literal
end
