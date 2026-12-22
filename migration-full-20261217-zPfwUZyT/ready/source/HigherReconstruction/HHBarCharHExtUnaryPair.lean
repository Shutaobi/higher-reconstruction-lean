import HigherReconstruction.HHBarCharHExtUnaryDecode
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
/-- Only the restrictions of the minimal bar equation to arity at most two.
In particular the binary multiplication law is not a hypothesis on f. -/
theorem erase (x : Letters k A) : corestrict (BarTriangular.letter x) = x := by
  have e : (corestrict (k:=k) (A:=A)).comp BarTriangular.letter = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i a
    simp [letter_single,corestrict_word]
  exact LinearMap.congr_fun e x

theorem pair (g : A → ℤ) (z : ∀ i, m [i]=0) (i j : A) :
    insertionBar g m (word [i,j]) = BarTriangular.letter (m [i,j]) := by
  have s : insertionSites [i,j] = [([],[i],[j]),([],[i,j],[]),([i],[j],[])] := rfl
  rw [insertionBar_word,s]
  simp [insertAt,z,BarTriangular.degree,sign_zero,word_nil]

theorem minimal (g : A → ℤ) (z : ∀ i, m [i]=0) (x : Letters k A) :
    insertionBar g m (BarTriangular.letter x)=0 := by
  have e : (insertionBar g m).comp BarTriangular.letter=0 := by
    apply Finsupp.lhom_ext
    intro i a
    have s : insertionSites [i] = [([],[i],[])] := rfl
    simp [letter_single,insertionBar_word,s,insertAt,z]
  exact LinearMap.congr_fun e x

theorem singleton (f : List A → Letters k B) (x : Letters k A) :
    expand f (BarTriangular.letter x)=BarTriangular.letter (unary f x) := by
  have e : (expand f).comp BarTriangular.letter = BarTriangular.letter.comp (unary f) := by
    apply Finsupp.lhom_ext
    intro i a
    simp [letter_single,unary]
  exact LinearMap.congr_fun e x

theorem unsuspend (z : ∀ i, m [i]=0) (z' : ∀ i, r [i]=0)
    (gc : Graded g h f)
    (chain : (expand f).comp (insertionBar g m) = (insertionBar h r).comp (expand f))
    (X₂ : Letters k A →ₗ[k] Letters k A →ₗ[k] Letters k A)
    (Y₂ : Letters k B →ₗ[k] Letters k B →ₗ[k] Letters k B)
    (a : ∀ i j, m [i,j] = koszulSign k (g i) • X₂ (Finsupp.single i 1) (Finsupp.single j 1))
    (b : ∀ i j, r [i,j] = koszulSign k (h i) • Y₂ (Finsupp.single i 1) (Finsupp.single j 1))
    (i j : A) : unary f (X₂ (Finsupp.single i 1) (Finsupp.single j 1)) = Y₂ (f [i]) (f [j]) := by
  let D := corestrict.comp (insertionBar h r)
  have y (p q : B) : D (word [p,q]) =
      koszulSign k (h p) • Y₂ (Finsupp.single p 1) (Finsupp.single q 1) := by
    unfold D;rw [LinearMap.comp_apply,pair h z',erase,b]
  have two : expand f (word [i,j]) =
      BarTriangular.letter (f [i]) * BarTriangular.letter (f [j]) + BarTriangular.letter (f [i,j]) := by
    rw [expand_word,show cuts [i,j] = [[[i],[j]],[[i,j]]] from rfl]
    simp
  have gr : ∀ p ∈ (f [i]).support, h p = g i := by
    intro p hp;simpa [BarTriangular.degree] using gc [i] (by simp) p hp
  have eq := LinearMap.congr_fun chain (word [i,j])
  rw [LinearMap.comp_apply,pair g z,singleton,LinearMap.comp_apply,two,map_add,minimal h z',
    add_zero] at eq
  have e : unary f (m [i,j]) = D (BarTriangular.letter (f [i]) * BarTriangular.letter (f [j])) := by
    rw [← erase (unary f _),eq];rfl
  rw [signed_binary _ h Y₂ y,parityLetter_grade _ _ _ gr,map_smul,LinearMap.smul_apply,a,map_smul] at e
  simpa only [sign_smul_involutive] using
    congrArg (fun t : Letters k B => koszulSign k (g i) • t) e

#print axioms unsuspend
end Taylor
end Unary
end HExt
end HigherReconstruction.Characteristic.K
