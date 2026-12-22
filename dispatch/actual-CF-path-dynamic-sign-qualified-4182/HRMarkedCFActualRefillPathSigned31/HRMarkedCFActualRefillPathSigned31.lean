import HigherReconstruction.HRMarkedCFActualRefillHomogeneous31
import HigherReconstruction.HRMarkedCFActualRefillPathScalar31

/-! The path character of the actual crossed CF evaluation, not an
independent sign hypothesis. Each sign crosses the current degrees
after the preceding arrows were allocated. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarCoderivation
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

def cfActualUnsignedRefillPath31 (P : Palette k I) {n : ℕ} :
    (rs : List (Option I)) → (Fin rs.length → Fin n) →
      (Fin n → Exterior k I) → Exterior k I
  | [], _, x => (List.ofFn x).prod
  | r::rs, p, x => cfActualUnsignedRefillPath31 P rs (fun i => p i.succ)
      (cfActualRefillUnsigned31 P r x (p (0 : Fin (rs.length+1))))

def cfActualRefillPathExponent31 {n : ℕ} :
    (rs : List (Option I)) → (Fin rs.length → Fin n) → (Fin n → Angle.Pair) → ℤ
  | [], _, _ => 0
  | r::rs, p, d =>
      let j := p (0 : Fin (rs.length+1))
      (∑ i, cfActualRefillPrefixAt31 r d j i) +
        cfActualRefillPathExponent31 rs (fun i => p i.succ) (cfActualRefillDegree31 r d j)

theorem cfActualRefillPath_signed31 (P : Palette k I) {n : ℕ}
    (rs : List (Option I)) (p : Fin rs.length → Fin n)
    (x : Fin n → Exterior k I) (d : Fin n → Angle.Pair)
    (hx : ∀ i, Angle.Hom (x i) (d i)) :
    cfActualRefillPath31 P rs p x =
      koszulSign k (cfActualRefillPathExponent31 rs p d) •
        cfActualUnsignedRefillPath31 P rs p x := by
  induction rs generalizing x d with
  | nil => simp [cfActualRefillPath31,cfActualRefillPathExponent31,
      cfActualUnsignedRefillPath31,koszulSign]
  | cons r rs ih =>
    let j := p (0 : Fin (rs.length+1))
    let p' : Fin rs.length → Fin n := fun i => p i.succ
    let z := cfActualRefillPrefixAt31 r d j
    let x' := cfActualRefillUnsigned31 P r x j
    let d' := cfActualRefillDegree31 r d j
    have e : cfActualRefillState31 P r x j = fun i => koszulSign k (z i) • x' i :=
      funext fun i => cfActualRefillState_signed31 P r j hx i
    have hh : ∀ i, Angle.Hom (x' i) (d' i) := cfActualRefillUnsigned_hom31 P r j hx
    change cfActualRefillPath31 P rs p' (cfActualRefillState31 P r x j) =
      koszulSign k ((∑ i, z i)+cfActualRefillPathExponent31 rs p' d') •
        cfActualUnsignedRefillPath31 P rs p' x'
    rw [e,cfActualRefillPath_scale31,ih p' x' d' hh,CF.sum_sign,smul_smul,HigherReconstruction.BarMarked.koszulSign_add]

#print axioms cfActualRefillPath_signed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
