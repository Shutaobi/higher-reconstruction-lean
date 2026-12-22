import HigherReconstruction.HHBarBareTarget
import HigherReconstruction.HHBarSmithParity

/-! The signed deconcatenation identity for the actual plus convention of
`KoszulChoice.Operator`: the source insertion need not yet square to
zero. This is the curvature term needed at the first unprocessed arity,
and does not choose or replace the native target. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.HHBarMap HigherReconstruction.HHPrimitive
  HigherReconstruction.HHPrimitive.COS.Back
  HigherReconstruction.Characteristic.Unfold
open scoped TensorProduct

universe u
variable {k A : Type u} [Field k] (X : HigherReconstruction.HHPrimitive.COS.AlgebraDG k) (g : A → ℤ)
set_option maxHeartbeats 680000

private theorem originalPlus_conv_compInsertion31 (m : List A → Letters k A)
    (F G : Words k A →ₗ[k] X.T) :
    (combine X F G).comp (insertionBar g m) =
      combine X (F.comp (insertionBar g m)) G +
        combine X (F.comp (parity g)) (G.comp (insertionBar g m)) := by
  have odd : BarCoderivation.Odd g (insertionBar g m) := insertion_odd _ _
  unfold BarCoderivation.Odd Relative at odd
  simp only [combine,conv,LinearMap.comp_assoc,odd,LinearMap.add_comp,LinearMap.comp_add]
  simp only [← LinearMap.comp_assoc,← TensorProduct.map_comp,LinearMap.comp_id]

def originalPlusTransferDefect31 (m : List A → Letters k A)
    (F : Words k A →ₗ[k] X.T) : Words k A →ₗ[k] X.T :=
  X.d.comp F + DGSide.quadratic g F - F.comp (insertionBar g m)

theorem originalPlusTransfer_curvedBianchi31 (m : List A → Letters k A)
    (F : Words k A →ₗ[k] X.T) (hm : Parity g g 1 m) (hF : Weight X g 1 F) :
    let B := insertionBar g m
    let E := originalPlusTransferDefect31 X g m F
    X.d.comp E + E.comp B =
      combine X (E.comp (parity g)) F - combine X F E - F.comp (B.comp B) := by
  let B := insertionBar g m
  let P : Words k A →ₗ[k] Words k A := parity g
  let Q := combine X (F.comp P) F
  let E := X.d.comp F + Q - F.comp B
  have pp : P.comp P = LinearMap.id := parity_sq g
  have fp : (F.comp P).comp P = F := by
    rw [LinearMap.comp_assoc,pp,LinearMap.comp_id]
  have pb : P.comp B = -(B.comp P) := LinearMap.ext (Smith.insert_sign hm)
  have dd : X.d.comp X.d = 0 := LinearMap.ext (X.valid.square)
  have ddF : X.d.comp (X.d.comp F) = 0 := by
    rw [← LinearMap.comp_assoc,dd,LinearMap.zero_comp]
  have dQ : X.d.comp Q =
      combine X ((X.d.comp F).comp P) F - combine X F (X.d.comp F) := by
    have h := dg_odd X g (F.comp P) F (weight_parity X g F hF)
    change X.d.comp Q = combine X (X.d.comp (F.comp P)) F -
      combine X ((F.comp P).comp P) (X.d.comp F) at h
    rw [fp,← LinearMap.comp_assoc P F X.d] at h
    exact h
  have qB : Q.comp B =
      -(combine X ((F.comp B).comp P) F) + combine X F (F.comp B) := by
    have h := originalPlus_conv_compInsertion31 X g m (F.comp P) F
    change Q.comp B = combine X ((F.comp P).comp B) F +
      combine X ((F.comp P).comp P) (F.comp B) at h
    rw [fp,LinearMap.comp_assoc B P F,pb,LinearMap.comp_neg,
      ← LinearMap.comp_assoc P B F] at h
    simpa only [combine,conv_neg₁] using h
  have qP : Q.comp P = combine X F (F.comp P) := by
    change (conv (LinearMap.mul k X.T) (F.comp P) F).comp P = _
    rw [conv_pre _ _ _ (parity_coal g),fp]
  have triple : combine X (Q.comp P) F = combine X F Q := by
    rw [qP]
    exact conv_assoc _ _ _ _ (fun a b c => mul_assoc a b c) F (F.comp P) F
  have dE : X.d.comp E =
      combine X ((X.d.comp F).comp P) F - combine X F (X.d.comp F) -
        (X.d.comp F).comp B := by
    dsimp only [E]
    rw [LinearMap.comp_sub,LinearMap.comp_add,ddF,zero_add,dQ,← LinearMap.comp_assoc B F X.d]
  have eB : E.comp B =
      (X.d.comp F).comp B +
        (-(combine X ((F.comp B).comp P) F) + combine X F (F.comp B)) -
        F.comp (B.comp B) := by
    dsimp only [E]
    rw [LinearMap.sub_comp,LinearMap.add_comp,qB,LinearMap.comp_assoc B B F]
  have eLeft : combine X (E.comp P) F =
      combine X ((X.d.comp F).comp P) F + combine X F Q -
        combine X ((F.comp B).comp P) F := by
    dsimp only [E]
    rw [LinearMap.sub_comp,LinearMap.add_comp]
    simp only [combine,conv_sub₁,conv_add₁]
    rw [show conv (LinearMap.mul k X.T) (Q.comp P) F =
      conv (LinearMap.mul k X.T) F Q from triple]
  have eRight : combine X F E =
      combine X F (X.d.comp F) + combine X F Q - combine X F (F.comp B) := by
    dsimp only [E]
    simp only [combine,conv_sub₂,conv_add₂]
  change X.d.comp E + E.comp B = combine X (E.comp P) F -
    combine X F E - F.comp (B.comp B)
  rw [dE,eB,eLeft,eRight]
  abel

#print axioms originalPlusTransfer_curvedBianchi31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
