import HigherReconstruction.DiagonalBRTVStrictPresentedTaylorGrade31

/-! The strict framed arrow preserves the original unit, not just an
arbitrary basis vector. Strict unitality on displayed labels is used
only when those labels are the two literal unit vectors. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Presented
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.K.HExt.Unary
universe u v w w'
variable {k : Type u} [Field k]
  {D E : DiagonalDGA.Algebra.{u,v} k}
  {A : Type w} {B : Type w'} {g : A → ℤ} {h : B → ℤ}
  {r : List A → Letters k A} {s : List B → Letters k B}
  (U : Presented D g r) (V : Presented E h s)
  (f : DiagonalDGA.Morphism (RingHom.id k) D E)
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 105000

theorem strictFrameLetters_unitCode31 :
    U.strictFrameLetters31 V f (U.code 0 D.u) = V.code 0 E.u := by
  rw [U.strictFrameLetters_onCode31 V f 0 D.u,f.one]

theorem strictFrameTaylor_originalUnits31 {i : A} {j : B}
    (ui : U.code 0 D.u = Finsupp.single i 1)
    (uj : V.code 0 E.u = Finsupp.single j 1) :
    HigherReconstruction.HHBarMap.Strict i j (Taylor.strict (U.strictFrameLetters31 V f)) := by
  constructor
  · rw [Taylor.strict,corestrict_word,← ui]
    exact (U.strictFrameLetters_unitCode31 V f).trans uj
  · intro w _ hw
    match w with
    | [] | [_] => simp at hw
    | _::_::_ => simp [Taylor.strict,corestrict_word]

#print axioms strictFrameLetters_unitCode31
#print axioms strictFrameTaylor_originalUnits31
end HigherReconstruction.Characteristic.Unfold.Presented
