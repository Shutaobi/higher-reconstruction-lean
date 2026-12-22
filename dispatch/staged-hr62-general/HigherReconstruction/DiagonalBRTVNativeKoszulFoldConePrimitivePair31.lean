import HigherReconstruction.DiagonalBRTVNativeKoszulFoldConeMatrix31

/-! Transport the true odd primitive of the original folded native cone
to its exact triangular Fold carrier. No arrow inverse is assumed. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F}
variable (f : A ⟶ B)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem coneFoldCurvedPair_apply31 (z : coneFoldPairCarrier31 A B) :
    coneFoldCurvedPair31 f z =
      (foldTotalCurved31 B z.1 + foldTotalMap31 f z.2, -(foldTotalCurved31 A z.2)) := by
  apply Prod.ext
  · change (foldTotalD31 B z.1 + foldTotalMap31 f z.2) + foldTotalH31 B z.1 =
      (foldTotalD31 B z.1 + foldTotalH31 B z.1) + foldTotalMap31 f z.2
    abel
  · change -(foldTotalD31 A z.2) + -(foldTotalH31 A z.2) =
      -(foldTotalD31 A z.2 + foldTotalH31 A z.2)
    abel

def coneFoldTransportEnd31
    (u : Module.End (P k I) (foldTotalCarrier31 (koszulNativeConeObj31 f))) :
    Module.End (P k I) (coneFoldPairCarrier31 A B) :=
  (coneFoldToPair31 f).comp (u.comp (coneFoldFromPair31 f))

theorem coneFoldPrimitivePair31 (hf : quasi31 F f)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
    (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i)) :
    ∃ W : Module.End (P k I) (coneFoldPairCarrier31 A B),
      (∀ z, coneFoldCurvedPair31 f (W z) + W (coneFoldCurvedPair31 f z) = z) ∧
      (∀ p q : ℤ, q%2=(p+1)%2 → ∀ z,
        coneFoldParityPair31 q (W z) = W (coneFoldParityPair31 p z)) := by
  obtain ⟨u,hu,huP⟩ := koszulNativeConeFold_primitive31 f hf hA hB
  let P := coneFoldToPair31 f
  let I := coneFoldFromPair31 f
  let D := foldTotalCurved31 (koszulNativeConeObj31 f)
  let E := coneFoldCurvedPair31 f
  have ePI (z : coneFoldPairCarrier31 A B) : P (I z) = z :=
    LinearMap.congr_fun (coneFoldToPair_from31 f) z
  have eIP (z : foldTotalCarrier31 (koszulNativeConeObj31 f)) : I (P z) = z :=
    LinearMap.congr_fun (coneFoldFromPair_to31 f) z
  have hD (z : foldTotalCarrier31 (koszulNativeConeObj31 f)) : P (D z) = E (P z) :=
    LinearMap.congr_fun (coneFoldToPair_curved31 f) z
  have hDI (z : coneFoldPairCarrier31 A B) : I (E z) = D (I z) :=
    (congrArg (fun v => I (E v)) (ePI z).symm).trans
      ((congrArg I (hD (I z)).symm).trans (eIP (D (I z))))
  refine ⟨coneFoldTransportEnd31 f u,?_,?_⟩
  · intro z
    change E (P (u (I z))) + P (u (I (E z))) = z
    calc
      _ = P (D (u (I z))) + P (u (I (E z))) :=
        congrArg₂ (·+·) (hD (u (I z))).symm rfl
      _ = _ := by
        have h : D (u (I z)) + u (D (I z)) = I z := LinearMap.congr_fun hu (I z)
        rw [hDI,← map_add,h,ePI]
  · intro p q hpq z
    let pC := foldParityProject31 (koszulNativeConeObj31 f) p
    let qC := foldParityProject31 (koszulNativeConeObj31 f) q
    let pP := coneFoldParityPair31 (A:=A) (B:=B) p
    let qP := coneFoldParityPair31 (A:=A) (B:=B) q
    have hF (j : ℤ) (z : foldTotalCarrier31 (koszulNativeConeObj31 f)) :
        P (foldParityProject31 (koszulNativeConeObj31 f) j z) = coneFoldParityPair31 j (P z) :=
      LinearMap.congr_fun (coneFoldToPair_parity31 f j) z
    have hI : I (pP z) = pC (I z) :=
      (congrArg (fun v => I (pP v)) (ePI z).symm).trans
        ((congrArg I (hF p (I z)).symm).trans (eIP (pC (I z))))
    change qP (P (u (I z))) = P (u (I (pP z)))
    calc
      _ = P (qC (u (I z))) := (hF q (u (I z))).symm
      _ = P (u (pC (I z))) := congrArg P (LinearMap.congr_fun (huP p q hpq) (I z))
      _ = _ := congrArg (fun v => P (u v)) hI.symm

#print axioms coneFoldCurvedPair_apply31
#print axioms coneFoldPrimitivePair31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
