import HigherReconstruction.PaperJoins.Sec043OriginalNormalizedHomRecode
import HigherReconstruction.PaperJoins.Sec043OriginalFiveCriteria

/-! Translate the ordinary Hom adjunction of the unital enveloping dg algebra
on the chosen minimal source, in the suspended-word convention, into the
precise native input. No basis with a nonzero unit is required on a zero
target. The quasi-isomorphism input concerns the first map of this same unit. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation HigherReconstruction.BarVariation
  HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.HHArityCone
open HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.HHPrimitive.COS.OneObjectSigns

universe u
variable {k J R : Type u} [Field k] [Ring R] [Algebra k R]

private def strictToZeroTarget43 (U Y : AlgebraDG k) [Subsingleton Y.T] :
    StrictDG U.W U.d Y.W Y.d where
  alg := {
    toFun := fun _ => 0
    map_one' := Subsingleton.elim _ _
    map_mul' := fun _ _ => Subsingleton.elim _ _
    map_zero' := rfl
    map_add' := fun _ _ => Subsingleton.elim _ _
    commutes' := fun _ => Subsingleton.elim _ _ }
  grade := fun _ => (Y.W _).zero_mem
  chain := fun _ => Subsingleton.elim _ _

private def zeroTargetAdjunction43 (M : Model k J R) (U Y : AlgebraDG k) [Subsingleton Y.T] :
    StrictDG U.W U.d Y.W Y.d ≃ {p : Words k J →ₗ[k] Y.T // Taylor M Y.W Y.d p} := by
  let ex := subsingletonTarget M Y
  let z : {p : Words k J →ₗ[k] Y.T // Taylor M Y.W Y.d p} :=
    ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩
  exact {
    toFun := fun _ => z
    invFun := fun _ => strictToZeroTarget43 U Y
    left_inv := fun _ => StrictDG.ext (fun _ => Subsingleton.elim _ _)
    right_inv := fun _ => Subtype.ext (LinearMap.ext (fun _ => Subsingleton.elim _ _)) }

/-- The value of the original unary suspended map, projected to the actual
cohomology quotient. Its cocycle property follows from the whole bar law.
This definition does not choose a quasi-isomorphism on cohomology. -/
def originalOrdinaryRhoH43 (M : Model k J R) (m : ∀ a, M.m [a] = 0)
    (U : AlgebraDG k) (B : HomBasis U) (rho : normalizedRawHom43 B M)
    (q : ℤ) (x : Top k M.g q) : At.H U.W U.d (q+1) :=
  (At.boundaries U.W U.d (q+1)).mkQ
    ⟨B.ev (unary rho.val (out k M.g q x)), by
      rw [← normalizedRawHom_unaryCycle43 B M m rho q x]
      exact (unaryLift ((normalizedRawHomEquivTaylor43 B M) rho).property m q x).property⟩

theorem originalCOS35OfOrdinaryNormalizedAdjunction43
    (M : Model k J R) (m : ∀ a, M.m [a] = 0)
    (U : AlgebraDG k) (BU : HomBasis U) (rho : normalizedRawHom43 BU M)
    (adj : ∀ (Y : AlgebraDG k) (B : HomBasis Y),
      StrictDG U.W U.d Y.W Y.d ≃ normalizedRawHom43 B M)
    (composition : ∀ (Y : AlgebraDG k) (B : HomBasis Y)
      (g : StrictDG U.W U.d Y.W Y.d) (w : List J),
      B.ev (((adj Y B) g).val w) = g.alg (BU.ev (rho.val w)))
    (quasi : ∀ q, Function.Bijective (originalOrdinaryRhoH43 M m U BU rho q)) :
    originalCOS35At43 M m := by
  classical
  let t := (normalizedRawHomEquivTaylor43 BU M) rho
  let A (Y : AlgebraDG k) : StrictDG U.W U.d Y.W Y.d ≃
      {p : Words k J →ₗ[k] Y.T // Taylor M Y.W Y.d p} :=
    if h : Subsingleton Y.T then
      letI := h
      zeroTargetAdjunction43 M U Y
    else
      letI : Nontrivial Y.T := (subsingleton_or_nontrivial Y.T).resolve_left h
      (adj Y (HomBasis.choose Y)).trans (normalizedRawHomEquivTaylor43 (HomBasis.choose Y) M)
  refine ⟨U,t,A,?_,?_⟩
  · intro Y g w
    by_cases h : Subsingleton Y.T
    · exact h.elim _ _
    · letI : Nontrivial Y.T := (subsingleton_or_nontrivial Y.T).resolve_left h
      dsimp only [A]
      rw [dif_neg h]
      exact (normalizedRawHom_word43 (HomBasis.choose Y) M ((adj Y (HomBasis.choose Y)) g) w).trans
        ((composition Y (HomBasis.choose Y) g w).trans (congrArg g.alg (normalizedRawHom_word43 BU M rho w)).symm)
  · intro q
    have e : (fun x => classes t.property m q x) = originalOrdinaryRhoH43 M m U BU rho q := by
      funext x
      apply congrArg ((At.boundaries U.W U.d (q+1)).mkQ)
      exact Subtype.ext (normalizedRawHom_unaryCycle43 BU M m rho q x)
    change Function.Bijective (fun x => classes t.property m q x)
    rw [e]
    exact quasi q

#print axioms originalOrdinaryRhoH43
#print axioms originalCOS35OfOrdinaryNormalizedAdjunction43
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end
