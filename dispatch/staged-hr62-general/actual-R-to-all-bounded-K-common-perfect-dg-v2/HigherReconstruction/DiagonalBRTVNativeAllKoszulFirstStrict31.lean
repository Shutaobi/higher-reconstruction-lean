import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectLabel31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFoldLift31

/-! First leg from the actual sized projective Cohs quotient to the
same all-bounded K perfect quotient. This uses literal inclusion
on the projective Hom carriers, and requires only that genuine
acyclic labels belong to the original R-perfect full subcategory. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable)
open DiagonalEnriched (Acyclic)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

abbrev NativeAllKoszulAcyclicMarker31 :=
  ∀ A : actualKoszulFiniteProjectiveObj31 F,
    Acyclic A.val.base.cochain → nativeAllKoszulPerfectLabel31 s A.val

def nativeAllKoszulProjectiveFreeIngress31 :
    Table.StrictConeFunctor31 (liftTable (actualKoszulFiniteProjectiveCohsTable31 F)) Q.dg
      (fun A => A.val) where
  map A B := Q.ingress.map A.val B.val
  unit A := Q.ingress.unit A.val
  comp := by
    intro A B C p q n e f g
    exact Q.ingress.comp (a:=A.val) (b:=B.val) (c:=C.val) e f g

variable [Fintype I]
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (hAcyc : NativeAllKoszulAcyclicMarker31 s)

def nativeAllKoszulFirstStrictExtension31 :
    Table.ExactDrinfeldStrictExtension31 Q₁.ingress
      (nativeAllKoszulProjectiveFreeIngress31 s Q) Q₁.epsilon
      (fun A h => Q.epsilon A.val (hAcyc A h)) :=
  Q₁.extend Q.dg (fun A => A.val) (nativeAllKoszulProjectiveFreeIngress31 s Q)
    (fun A h => Q.epsilon A.val (hAcyc A h)) (fun A h => Q.d_epsilon A.val (hAcyc A h))

def nativeAllKoszulFirstStrict31 :
    Table.StrictConeFunctor31 Q₁.dg Q.dg (fun A => A.val) :=
  (nativeAllKoszulFirstStrictExtension31 s Q Q₁ hAcyc).extension

omit [Fintype I] in
theorem nativeAllKoszulFirstStrict_source31
    (A B : actualKoszulFiniteProjectiveObj31 F) (n : ℤ)
    (x : ((liftTable (actualKoszulFiniteProjectiveCohsTable31 F)).hom A B).X n) :
    ((nativeAllKoszulFirstStrict31 s Q Q₁ hAcyc).map A B).app n ((Q₁.ingress.map A B).app n x) =
      (Q.ingress.map A.val B.val).app n x :=
  (nativeAllKoszulFirstStrictExtension31 s Q Q₁ hAcyc).onSource A B n x

#print axioms nativeAllKoszulProjectiveFreeIngress31
#print axioms nativeAllKoszulFirstStrictExtension31
#print axioms nativeAllKoszulFirstStrict31
#print axioms nativeAllKoszulFirstStrict_source31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
