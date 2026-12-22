import HigherReconstruction.DiagonalBRTVNativeKbRLinearCycles31
import Mathlib.LinearAlgebra.Quotient.Defs

/-! The actual degree-zero R-linear quotient of the same bounded Hom
rows. The class map from original chain arrows has exactly the old
chainToKb kernel relation and hits every class. No category structure
is transported in this file. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

abbrev actualNativeKbRHomQuotient31 (A B : BoundedCoh R) :=
  ↥(actualNativeKbRCycles31 A B) ⧸ actualNativeKbRBoundaries31 A B

def actualNativeKbRClassOfChain31 (f : A ⟶ B) : actualNativeKbRHomQuotient31 A B :=
  (actualNativeKbRBoundaries31 A B).mkQ (actualNativeKbRChainCycleEquiv31 A B f)

theorem actualNativeKbRClassOfChain_eq_iff31 (f g : A ⟶ B) :
    actualNativeKbRClassOfChain31 f = actualNativeKbRClassOfChain31 g ↔
      (chainToKb R).map f = (chainToKb R).map g :=
  (Submodule.Quotient.eq (p:=actualNativeKbRBoundaries31 A B)
    (x:=actualNativeKbRChainCycleEquiv31 A B f) (y:=actualNativeKbRChainCycleEquiv31 A B g)).trans
    (actualNativeKbRChainQuotEquals31 f g).symm

theorem actualNativeKbRClassOfChain_surj31 (A B : BoundedCoh R) :
    Function.Surjective (actualNativeKbRClassOfChain31 (A:=A) (B:=B)) := by
  intro q
  obtain ⟨z,hz⟩ := (actualNativeKbRBoundaries31 A B).mkQ_surjective q
  refine ⟨(actualNativeKbRChainCycleEquiv31 A B).symm z, ?_⟩
  exact (congrArg (fun c : ↥(actualNativeKbRCycles31 A B) =>
    (actualNativeKbRBoundaries31 A B).mkQ c)
    ((actualNativeKbRChainCycleEquiv31 A B).apply_symm_apply z)).trans hz

#print axioms actualNativeKbRHomQuotient31
#print axioms actualNativeKbRClassOfChain31
#print axioms actualNativeKbRClassOfChain_eq_iff31
#print axioms actualNativeKbRClassOfChain_surj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
