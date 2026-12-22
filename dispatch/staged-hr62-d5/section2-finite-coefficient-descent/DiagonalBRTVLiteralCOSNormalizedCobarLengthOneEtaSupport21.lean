import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthFiltration21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarOriginalPrefix21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEtaLinear21

/-! The base of the finite peeling: every actual clean coordinate
in length at most one is the image of the original eta on a letter,
in the exact same degree. The empty clean word corresponds to the
chosen unit letter, not to a new letter or quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked
variable {J : ℤ → Type} (u : Sigma J)

private theorem cleanLetterLength_leOne_list21 (xs : List (CleanBlock21 u))
    (h : (xs.map fun b => b.val.val.length).sum ≤ 1) :
    xs = [] ∨ ∃ b : CleanBlock21 u, xs = [b] ∧ b.val.val.length = 1 := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons b bs =>
    have hp := normalizedCobCleanBlock_length_pos21 u b
    cases bs with
    | nil =>
      change b.val.val.length+0 ≤ 1 at h
      exact Or.inr ⟨b,rfl,by omega⟩
    | cons c cs =>
      have hc := normalizedCobCleanBlock_length_pos21 u c
      change b.val.val.length+(c.val.val.length+(cs.map fun d => d.val.val.length).sum) ≤ 1 at h
      omega

theorem normalizedCobCleanLetterLength_leOne_shape21 (w : FreeMonoid (CleanBlock21 u))
    (h : normalizedCobCleanLetterLength21 u w ≤ 1) :
    FreeMonoid.toList w = [] ∨
      ∃ b : CleanBlock21 u, FreeMonoid.toList w = [b] ∧ b.val.val.length = 1 :=
  cleanLetterLength_leOne_list21 u (FreeMonoid.toList w) h

variable {k : Type} [Field k] {m : Ops k (Sigma J)}

private theorem etaBaseLetter_fiber21 (i : ℤ) (a : Sigma J) (ha : susp J a = i-1) :
    Finsupp.single a (1:k) ∈ Characteristic.Unfold.Fiber k (susp J) (i-1) := by
  apply Characteristic.Unfold.fiber_iff.mpr
  intro b hb
  have e : b = a := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
  subst b
  exact ha

theorem normalizedCobLengthOneIntegralSupport_eta21 (st : StrictMinimal (susp J) u m) (i : ℤ)
    (x : normalizedCobIntegralPiece21 k u i) (hx : x.val ∈ normalizedCobLengthAtMost21 k u 1)
    (w : FreeMonoid (CleanBlock21 u)) (hw : w ∈ (normalizedCobCleanWordCoordinates21 k u x.val).support) :
    ∃ a : Sigma J, Finsupp.single a (1:k) ∈ Characteristic.Unfold.Fiber k (susp J) (i-1) ∧
      normalizedCobCleanWordCoordinates21 k u (normalizedCobEtaLinear21 k u (Finsupp.single a (1:k))) =
        MonoidAlgebra.single w (1:k) := by
  have hl := (mem_normalizedCobLengthAtMost21 u 1 x.val).mp hx w hw
  have hd := (mem_normalizedCobIntegralPiece21 u i x.val).mp x.property w hw
  change degree (normalizedCobCleanBlockDegree21 (u:=u)) (FreeMonoid.toList w) = i at hd
  rcases normalizedCobCleanLetterLength_leOne_shape21 u w hl with hnil | ⟨b,hb,hbL⟩
  · rw [hnil] at hd
    have hi : i = 0 := hd.symm
    have hs : susp J u = i-1 := by
      rw [hi]
      exact st.unit_degree ()
    refine ⟨u,etaBaseLetter_fiber21 i u hs,?_⟩
    have hh : MonoidAlgebra.single w (1:k) = word ([] : List (CleanBlock21 u)) :=
      congrArg (fun xs : List (CleanBlock21 u) => MonoidAlgebra.single (FreeMonoid.ofList xs) (1:k)) hnil
    rw [normalizedCobEtaLinear_single21,one_smul,projectedCobOneBlock_unit21,map_one,hh,word_nil]
  · rw [hb] at hd
    have hg : degree (susp J) b.val.val + 1 = i := by
      simpa only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using hd
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hbL
    rw [ha] at hg
    have hg' : susp J a+1 = i := by
      simpa only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using hg
    refine ⟨a,etaBaseLetter_fiber21 i a (by omega),?_⟩
    let ba : NonemptyBlock21 J := ⟨[a],by simp⟩
    have he : b.val = ba := Subtype.ext ha
    have hh : MonoidAlgebra.single w (1:k) = word [b] :=
      congrArg (fun xs : List (CleanBlock21 u) => MonoidAlgebra.single (FreeMonoid.ofList xs) (1:k)) hb
    rw [normalizedCobEtaLinear_single21,one_smul,projectedCobOneBlock_nonempty21 u [a] ba.property]
    change normalizedCobCleanWordCoordinates21 k u (normalizedBlock21 (k:=k) u ba) = _
    rw [← he,normalizedCobCleanWordCoordinates_block21,hh]

#print axioms normalizedCobCleanLetterLength_leOne_shape21
#print axioms normalizedCobLengthOneIntegralSupport_eta21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
