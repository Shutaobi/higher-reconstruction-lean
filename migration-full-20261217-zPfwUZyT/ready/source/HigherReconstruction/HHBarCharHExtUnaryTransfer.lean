import HigherReconstruction.HHBarCharHExtUnaryProduct
import HigherReconstruction.HHBarCharHExtUnaryChange
import HigherReconstruction.HHBarCharHExtUnaryConjugate
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
namespace Taylor
variable {A B C : Type*} {g : A → ℤ} {h : B → ℤ} {m : List A → Letters k A}
    {r : List B → Letters k B} {f : List A → Letters k B}
variable {P : Layers k X} {Q : Layers k Y} {D : Weights P} {E : Weights Q}
    (T : Frame D) (S : Frame E) (c : List T.B → Letters k S.B)
open HigherReconstruction.BarNormalizedDefect HigherReconstruction.BarMarked
variable (L : Unary.Strict D E) {t : List S.B → Letters k S.B} (ht : Minimal S t)

variable [IsScalarTower k Y Y] [SMulCommClass k Y Y]
include ht in
theorem transferred : Minimal T (transfer (linear T S L) t) := by
  let u := linear T S L
  constructor
  · intro i
    have y : taylor t (BarTriangular.letter (u (Finsupp.single i 1))) = 0 := by
      rw [←corestrict_insertion S.g,LinearMap.comp_apply,minimal S.g ht.zero,map_zero]
    change u.symm (taylor t (diagonal u.toLinearMap (word [i]))) = _
    rw [diagonal_word,List.map_singleton,List.prod_singleton]
    exact (congrArg u.symm y).trans (map_zero _)
  · intro i j
    let D₀ := taylor t
    have eq (p q) : D₀ (word [p,q]) =
        koszulSign k (S.g p) • product S (Finsupp.single p 1) (Finsupp.single q 1) := by
      rw [product_single,←ht.pair]
      exact taylor_word _ _
    let x := Finsupp.single i (1:k)
    let y := Finsupp.single j (1:k)
    have w : ∀ p ∈ (u x).support, S.g p = T.g i := linear_weight T S L i
    have E₀ : product S (u x) (u y) = u (T.basis.repr (T.basis i*T.basis j)) := by
      change S.basis.repr (S.decode (S.basis.repr (L.e (T.decode x))) *
        S.decode (S.basis.repr (L.e (T.decode y)))) =
          S.basis.repr (L.e (T.decode (T.basis.repr _)))
      simp only [Frame.decode,LinearEquiv.symm_apply_apply,L.mul]
      change S.basis.repr (L.e (T.decode (Finsupp.single i 1)) *
        L.e (T.decode (Finsupp.single j 1))) = _
      rw [T.decode_single,T.decode_single]
    apply u.injective
    change u (u.symm (D₀ (diagonal u.toLinearMap (word [i,j])))) = _
    rw [LinearEquiv.apply_symm_apply,diagonal_word,List.map_cons,List.map_singleton,List.prod_cons,
      List.prod_singleton]
    change D₀ (BarTriangular.letter (u x) * BarTriangular.letter (u y)) = _
    rw [signed_binary _ S.g (product S) eq,parityLetter_grade _ _ _ w,map_smul,
      LinearMap.smul_apply,E₀,map_smul]

theorem transfer_sq (e : (insertionBar S.g t).comp (insertionBar S.g t) = 0) :
    let m' := transfer (linear T S L) t
    (insertionBar T.g m').comp (insertionBar T.g m') = 0 := by
  dsimp only
  rw [← conjugate_eq _ _ (linear_weight T S L)]
  apply LinearMap.ext
  intro x
  simp only [conjugate,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rw [← LinearMap.comp_apply (insertionBar S.g t),e,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

#print axioms transferred
#print axioms transfer_sq
end Taylor
end Unary
end HExt
end HigherReconstruction.Characteristic.K
