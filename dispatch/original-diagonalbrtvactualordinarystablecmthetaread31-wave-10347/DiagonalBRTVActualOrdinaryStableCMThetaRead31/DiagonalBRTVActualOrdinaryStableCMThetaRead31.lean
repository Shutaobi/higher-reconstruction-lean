import HigherReconstruction.DiagonalBRTVActualFrobeniusProjectiveRow31
import HigherReconstruction.DiagonalBRTVActualOrdinaryStableCMCategory31
import HigherReconstruction.DiagonalBRTVActualSYReferenceProjectiveStalk31

/-! The ordinary morphism part of the canonical stable-CM stalk comparison.
On the existing cross-Hom quotient, a zero class factors through the
actual finite free middle of a Frobenius row. The actual coherent Theta
map kills that factor. This does not assume any triangle exactness. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita SYStalk.OmegaCup31
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
open _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {R : Type} [CommRing R] [IsLocalRing R] {d : ℕ}

theorem actualOrdinaryStableCM_nullFactorsThroughChosenFree31 {A B : CMObj R d}
    (E : ActualFrobeniusProjectiveRow31 A) (f g : A.val.M →ₗ[R] B.val.M)
    (h : (nulls R A.val.M B.val.M).mkQ f = (nulls R A.val.M B.val.M).mkQ g) :
    ∃ u : E.J.val.M →ₗ[R] B.val.M, f-g = u.comp E.row.i := by
  let N : Submodule R (A.val.M →ₗ[R] B.val.M) := nulls R A.val.M B.val.M
  letI : Module.Free R E.J.val.M := E.free
  letI : Module.Finite R E.J.val.M := E.J.val.finite
  have hN : N = LinearMap.range (restrict B.val.M E.row.i) :=
    nulls_eq E.row E.scalarExtends B.val.M
  have hz : N.mkQ (f-g) = 0 := by rw [map_sub,h,sub_self]
  have hm : f-g ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hz
  have hh : f-g ∈ LinearMap.range (restrict B.val.M E.row.i) := hN ▸ hm
  obtain ⟨u,hu⟩ := hh
  exact ⟨u,hu.symm⟩

variable (k : Type) [Field k] [Algebra k R]
local notation "SYref" => (actualSYReferenceSingularity31 k (R:=R))

theorem actualOrdinaryStableCMTheta_eq_of_class_eq31 {A B : CMObj R d}
    (E : ActualFrobeniusProjectiveRow31 A) (f g : A.val.M →ₗ[R] B.val.M)
    (h : (nulls R A.val.M B.val.M).mkQ f = (nulls R A.val.M B.val.M).mkQ g) :
    (SYref).coh.fromMap (M:=A.val) (N:=B.val) f =
      (SYref).coh.fromMap (M:=A.val) (N:=B.val) g := by
  obtain ⟨u,hu⟩ := actualOrdinaryStableCM_nullFactorsThroughChosenFree31 E f g h
  letI : Module.Free R E.J.val.M := E.free
  letI : Module.Projective R E.J.val.M := inferInstance
  let p := (SYref).coh.fromMap (M:=A.val) (N:=B.val)
  have hz : p (u.comp E.row.i) = 0 :=
    actualSYReference_factorProjective_zero31 k (A:=A.val) (B:=B.val) (P:=E.J.val) E.row.i u
  exact sub_eq_zero.mp ((map_sub p f g).symm.trans ((congrArg p hu).trans hz))

/-- Evaluate on any preimage of the actual quotient map. The following
computation proves that the result does not depend on the representative. -/
def actualOrdinaryStableCMThetaRead31 (A B : CMObj R d) (x : StableHom R A.val.M B.val.M) :
    (SYref).model.dg.Hom ((SYref).coh.atModule A.val) ((SYref).coh.atModule B.val) 0 :=
  let N := nulls R A.val.M B.val.M
  (SYref).coh.fromMap (M:=A.val) (N:=B.val) (Classical.choose (N.mkQ_surjective x))

variable {I : Type} [Fintype I] {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

include s in
theorem actualOrdinaryStableCMThetaRead_mkQ31 (aAff : Affine F)
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) {A B : CMObj R d}
    (f : A.val.M →ₗ[R] B.val.M) :
    actualOrdinaryStableCMThetaRead31 k A B ((nulls R A.val.M B.val.M).mkQ f) =
      (SYref).coh.fromMap (M:=A.val) (N:=B.val) f := by
  let E := Classical.choice (actualFrobeniusProjectiveRow_nonempty31 s aAff d hcard hBase A)
  let N := nulls R A.val.M B.val.M
  let z := N.mkQ f
  let f₀ := Classical.choose (N.mkQ_surjective z)
  have h : N.mkQ f₀ = N.mkQ f := Classical.choose_spec (N.mkQ_surjective z)
  exact actualOrdinaryStableCMTheta_eq_of_class_eq31 k E f₀ f h

#print axioms actualOrdinaryStableCM_nullFactorsThroughChosenFree31
#print axioms actualOrdinaryStableCMTheta_eq_of_class_eq31
#print axioms actualOrdinaryStableCMThetaRead31
#print axioms actualOrdinaryStableCMThetaRead_mkQ31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
