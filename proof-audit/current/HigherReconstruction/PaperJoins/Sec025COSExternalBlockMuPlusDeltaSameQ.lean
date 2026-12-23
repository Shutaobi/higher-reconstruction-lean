import HigherReconstruction.LQProof
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarFreeSquare21
import HigherReconstruction.PaperJoins.Sec025COSSameNamedCanonicalQRawSlicesLeibniz

/- COS arXiv:2404.06610v3, §1.2, §3.1 (3.1): the original [-1]
on a generator negates the already signed B∞ differential; a proper
cut has sign (-1)^(ordinary degree of the *desuspended left block*).
Both readings are independent of the target quotient differential. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type}

def actualCOSOmegaBlock39 (m : Ops k (Sigma J)) (w : List (Sigma J)) :
    RawBlockAlgebra21 k J :=
  -(bareCobOneBlockLinear21 k (insertionBar (susp J) (-m) (word w))) +
    ((splits w).map (fun p =>
      koszulSign k (degree (susp J) p.1 + 1) •
        (bareCobOneBlock21 k p.1 * bareCobOneBlock21 k p.2))).sum

theorem actualCOSOmegaBlock_native39 (m : Ops k (Sigma J)) (w : List (Sigma J)) :
    actualCOSOmegaBlock39 m w = bareCobBlockDifferential21 m w := by
  have piece (l r : List (Sigma J)) :
      koszulSign k (degree (susp J) l+1) • (bareCobOneBlock21 k l * bareCobOneBlock21 k r) =
        -bareCobSplit21 k l r := by
    have oneSign : koszulSign k (1:ℤ) = -1 := by norm_num [koszulSign]
    rw [bareCobSplit21,add_sub_cancel_right,koszulSign_add,oneSign,mul_neg_one,neg_smul]
  have allCuts (ps : List (List (Sigma J) × List (Sigma J))) :
      (ps.map (fun p => koszulSign k (degree (susp J) p.1 + 1) •
        (bareCobOneBlock21 k p.1 * bareCobOneBlock21 k p.2))).sum =
      -(ps.map (fun p => bareCobSplit21 k p.1 p.2)).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [piece,ih]
      abel
  rw [actualCOSOmegaBlock39,FiniteTw.Composable.signed_insert,LinearMap.neg_apply,
    map_neg,neg_neg,allCuts,bareCobBlockDifferential21,sub_eq_add_neg]

/-- Free second tensor differential, constructed from COS μ+Δ and its
ordinary graded Leibniz rule, not by conjugating the native raw d. -/
def actualCOSOmegaOnFactors39 (m : Ops k (Sigma J)) :
    List (NonemptyBlock21 J) → RawBlockAlgebra21 k J
  | [] => 0
  | b::bs => actualCOSOmegaBlock39 m b.val * (bs.map (bareBlock21 k)).prod +
      (koszulSign k (degree (susp J) b.val+1) • bareBlock21 k b) * actualCOSOmegaOnFactors39 m bs

theorem actualCOSOmegaOnFactors_native39 (m : Ops k (Sigma J)) (bs : List (NonemptyBlock21 J)) :
    actualCOSOmegaOnFactors39 m bs =
      rawCobDifferential21 m ((bs.map (bareBlock21 k)).prod) := by
  induction bs with
  | nil => exact (rawCobDifferential_one21 m).symm
  | cons b bs ih =>
    change actualCOSOmegaBlock39 m b.val * (bs.map (bareBlock21 k)).prod +
        (koszulSign k (degree (susp J) b.val+1) • bareBlock21 k b) * actualCOSOmegaOnFactors39 m bs =
      rawCobDifferential21 m (bareBlock21 k b * (bs.map (bareBlock21 k)).prod)
    rw [rawCobDifferential_leibniz21,rawCobDifferential_block21,rawCobParity_block21,
      actualCOSOmegaBlock_native39,ih]

#print axioms actualCOSOmegaBlock_native39
#print axioms actualCOSOmegaOnFactors_native39
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap COSLift
variable {k A O : Type} [Field k] {J : ℤ → Type} {H : Incidence A O}

def actualCOSMacroFreeFactors39 (e : A → Sigma J) :
    (ps : List (List A)) → (∀ b ∈ ps, b ≠ []) → List (NonemptyBlock21 J)
  | [],_ => []
  | b::bs,hn =>
    ⟨b.map e,fun eq => hn b List.mem_cons_self (List.map_eq_nil_iff.mp eq)⟩ ::
      actualCOSMacroFreeFactors39 e bs (fun x hx => hn x (List.mem_cons_of_mem b hx))

private theorem factors_original39 (e : A → Sigma J) :
    ∀ (ps : List (List A)) (hn : ∀ b ∈ ps, b ≠ []),
      ((actualCOSMacroFreeFactors39 e ps hn).map (bareBlock21 k)).prod =
        (ps.map (fun b => bareCobOneBlock21 k (b.map e))).prod
  | [],_ => rfl
  | b::bs,hn => by
    have ne : b.map e ≠ [] := fun eq => hn b List.mem_cons_self (List.map_eq_nil_iff.mp eq)
    change bareBlock21 k ⟨b.map e,ne⟩ * ((actualCOSMacroFreeFactors39 e bs _).map (bareBlock21 k)).prod =
      bareCobOneBlock21 k (b.map e) * (bs.map (fun c => bareCobOneBlock21 k (c.map e))).prod
    rw [factors_original39 e bs _,bareCobOneBlock21,dif_neg ne]

/-- Same original vertex-labelled Hom and full original macro P, not merely an
identity in an uncoloured ambient algebra. bareRead is its fixed-Hom chart. -/
theorem actualCOSOmegaDifferential_onOriginalMacro39 (e : A → Sigma J)
    (M : Ops k (Sigma J)) {i l : O} (P : Macro H i l) :
    actualCOSOmegaOnFactors39 M (actualCOSMacroFreeFactors39 e P.val P.property.1) =
      rawCobDifferential21 M (bareRead k e P) :=
  (actualCOSOmegaOnFactors_native39 M _).trans
    (congrArg (rawCobDifferential21 M) (factors_original39 e P.val P.property.1))


/-- On this *specified* original macro the independently evaluated COS formula
has one fixed-Hom lift under the faithful raw reader. It projects to the actual
canonical quotient differential on the class of P. No second q can be chosen. -/
theorem actualCOSOmega_on_namedQuotient39 {g : A → ℤ} {u : O → A} {m : Ops k A}
    (W : Objectwise H g u m) {i l : O} (P : Macro H i l) :
    let e := originalCOSDegreeLabel21 g
    let M := fun w => Finsupp.mapDomain e (m (w.map e.symm))
    ∃! y : Macro H i l →₀ k,
      bareLinear k e i l y = actualCOSOmegaOnFactors39 M
        (actualCOSMacroFreeFactors39 e P.val P.property.1) ∧
      (unitSpan W i l).mkQ y = originalCobarQuotD21 W i l (cls W P) := by
  dsimp only
  let e := originalCOSDegreeLabel21 g
  let M : Ops k _ := fun w => Finsupp.mapDomain e (m (w.map e.symm))
  let x : Macro H i l →₀ k := Finsupp.single P 1
  let y := originalCobarLiftD21 W i l x
  have hb : bareLinear k e i l x = bareRead k e P := by
    change Finsupp.linearCombination k (fun Q : Macro H i l => bareRead k e Q) (Finsupp.single P 1) = _
    rw [Finsupp.linearCombination_single,one_smul]
  have hy : bareLinear k e i l y = actualCOSOmegaOnFactors39 M
      (actualCOSMacroFreeFactors39 e P.val P.property.1) :=
    ((originalCobarQuotD_certificate21 W i l).1 x).trans
      ((congrArg (rawCobDifferential21 M) hb).trans (actualCOSOmegaDifferential_onOriginalMacro39 e M P).symm)
  refine ⟨y,⟨hy,((originalCobarQuotD_certificate21 W i l).2.1 x).symm⟩,?_⟩
  intro z hz
  exact (bareLinear_injective_at_fixed_Hom21 (H:=H) e i l) (hz.1.trans hy.symm)

#print axioms actualCOSOmega_on_namedQuotient39

#print axioms actualCOSOmegaDifferential_onOriginalMacro39
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end