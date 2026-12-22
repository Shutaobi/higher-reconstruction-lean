import HigherReconstruction.PaperJoins.Sec025COSOrdinaryNestedPhysicalBarSite
import HigherReconstruction.PaperJoins.Sec025COSOrdinaryNestedOuterTaylorAccessor

/-! Ordinary (1.3) on original composable words. The dependency exposes
one coefficient read, actualOrdinaryCOS_pastedOuterTaylor_native21. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked
open scoped Classical BigOperators
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ}
  {u : O → A} {m : Ops k A}

private theorem ordinaryUnitPhaseSquare21 (d : ℤ) : koszulSign k d * koszulSign k d = 1 := by
  unfold koszulSign
  split <;> simp

/-- COS (1.3) has i=|r|, arity s=|v|; |l| is the number of tensor
factors to the left of the inserted operation of ordinary degree 2-s. -/
def actualCOS_ordinaryAssocExp21 (g : A → ℤ) (l v r : List A) : ℤ :=
  (r.length:ℤ) + (v.length:ℤ)*(l.length:ℤ) +
    (2-(v.length:ℤ))*(degree g l+(l.length:ℤ))

private theorem ordinaryNumericSite21 {w l v r : List A} {a : A}
    (site : (l,v,r) ∈ insertionSites w) (ha : g a = degree g v + 1) :
    koszulSign k (actualCOS_ordinaryAssocExp21 g l v r) =
      (koszulSign k (cosDesuspGamma21 g w) * koszulSign k (degree g l) *
        (-(koszulSign k (cosDesuspGamma21 g v)))) *
        (-(koszulSign k (cosDesuspGamma21 g (l++a::r)))) := by
  let B := (1-(v.length:ℤ))*degree g l+(l.length:ℤ)+(r.length:ℤ)
  have e : cosDesuspGamma21 g v + cosDesuspGamma21 g (l++a::r) +
      actualCOS_ordinaryAssocExp21 g l v r =
      cosDesuspGamma21 g w + degree g l + 2*B := by
    have he := originalCOSInsertionExponent21 g site ha
    dsimp only [actualCOS_ordinaryAssocExp21,B]
    simpa only [add_assoc] using he
  have ev : koszulSign k (2*B) = 1 := by rw [two_mul,koszulSign_add,ordinaryUnitPhaseSquare21]
  let V := koszulSign k (cosDesuspGamma21 g v)
  let O' := koszulSign k (cosDesuspGamma21 g (l++a::r))
  let U := koszulSign k (actualCOS_ordinaryAssocExp21 g l v r)
  let W' := koszulSign k (cosDesuspGamma21 g w)
  let L := koszulSign k (degree g l)
  have phase : V * O' * U = W' * L := by
    change koszulSign k _ * koszulSign k _ * koszulSign k _ = _
    rw [←koszulSign_add,←koszulSign_add,e,koszulSign_add,ev,mul_one,koszulSign_add]
  change U = W' * L * (-V) * (-O')
  calc
    U = (V*V)*(O'*O')*U := by rw [show V*V=1 from ordinaryUnitPhaseSquare21 _,
      show O'*O'=1 from ordinaryUnitPhaseSquare21 _,one_mul,one_mul]
    _ = (V*O'*U)*(-V)*(-O') := by ring
    _ = _ := by rw [phase]

/-- The ordinary Taylor term with an unshifted intervening arrow. The
tensor order and all endpoints are the same as for the signed Taylor. -/
def actualOrdinaryCOS_outerInsertion21 (W : Objectwise H g u m) {I S T J : O}
    (l : {w : List A // H.Path I S w}) (r : {w : List A // H.Path T J w}) :
    (HomLabel H S T →₀ k) →ₗ[k] Letters k A :=
  Finsupp.linearCombination k fun a : HomLabel H S T =>
    mixed H I J (actualOrdinaryCOSSourceOp21 W (l.val ++ a.val :: r.val)
      (path_join l.property (.cons a.property.1 a.property.2 r.property))).val

private theorem ordinarySignOnTrueFiber21 (W : Objectwise H g u m) {I S T J : O}
    (l : {w : List A // H.Path I S w}) (r : {w : List A // H.Path T J w})
    {w v : List A} (site : (l.val,v,r.val) ∈ insertionSites w)
    (Y : (zeroCode k (labels H g S T)).X (degree g v + 2)) :
    koszulSign k (actualCOS_ordinaryAssocExp21 g l.val v r.val) •
      actualOrdinaryCOS_outerInsertion21 W l r Y.val =
    koszulSign k (cosDesuspGamma21 g w) • (koszulSign k (degree g l.val) •
      actualOrdinaryCOS_pastedOuterTaylor21 W l r
        ((-(koszulSign k (cosDesuspGamma21 g v))) • Y.val)) := by
  let P := koszulSign k (actualCOS_ordinaryAssocExp21 g l.val v r.val) •
    actualOrdinaryCOS_outerInsertion21 W l r
  let c := koszulSign k (cosDesuspGamma21 g w) * koszulSign k (degree g l.val) *
    (-(koszulSign k (cosDesuspGamma21 g v)))
  let Q := c • actualOrdinaryCOS_pastedOuterTaylor21 W l r
  have single (a : HomLabel H S T) (ha : a ∈ Y.val.support) :
      P (Finsupp.single a 1) = Q (Finsupp.single a 1) := by
    have hg := (Finsupp.mem_supported k _).mp Y.property ha
    change g a.val = degree g v + 2 - 1 at hg
    have ha1 : g a.val = degree g v + 1 := by omega
    have eqs := ordinaryNumericSite21 (k:=k) (g:=g) (w:=w) (l:=l.val) (v:=v)
      (r:=r.val) (a:=a.val) site ha1
    change koszulSign k (actualCOS_ordinaryAssocExp21 g l.val v r.val) •
      (actualOrdinaryCOS_outerInsertion21 W l r (Finsupp.single a (1:k))) =
      c • (actualOrdinaryCOS_pastedOuterTaylor21 W l r (Finsupp.single a (1:k)))
    simp only [actualOrdinaryCOS_outerInsertion21,actualOrdinaryCOS_pastedOuterTaylor21,
      Finsupp.linearCombination_single,one_smul,smul_smul]
    rw [eqs,one_mul]
  have hPQ : P Y.val = Q Y.val := by
    have tot : (∑ a ∈ Y.val.support, Finsupp.single a (Y.val a)) = Y.val := Finsupp.sum_single _
    calc
      P Y.val = ∑ a ∈ Y.val.support, P (Finsupp.single a (Y.val a)) :=
        (congrArg P tot.symm).trans (map_sum P _ _)
      _ = ∑ a ∈ Y.val.support, Q (Finsupp.single a (Y.val a)) := by
        apply Finset.sum_congr rfl
        intro a ha
        have sc : Finsupp.single a (Y.val a) = (Y.val a) • Finsupp.single a (1:k) := by simp
        rw [sc,map_smul,map_smul,single a ha]
      _ = Q Y.val := (map_sum Q _ _).symm.trans (congrArg Q tot)
  change koszulSign k _ • actualOrdinaryCOS_outerInsertion21 W l r Y.val =
    c • actualOrdinaryCOS_pastedOuterTaylor21 W l r Y.val at hPQ
  simpa only [c,map_smul,smul_smul,mul_assoc] using hPQ

/-- The paper term for a real composable word, equals one single common
whole-input phase times the native suspended Taylor of this very site. -/
theorem actualOrdinaryCOS_paperStasheffSite21 (W : Objectwise H g u m) {I S T J : O}
    (l : {w : List A // H.Path I S w}) (r : {w : List A // H.Path T J w})
    {w v : List A} (pv : H.Path S T v) (site : (l.val,v,r.val) ∈ insertionSites w) :
    koszulSign k (actualCOS_ordinaryAssocExp21 g l.val v r.val) •
      actualOrdinaryCOS_outerInsertion21 W l r (actualOrdinaryCOSSourceOp21 W v pv).val =
    koszulSign k (cosDesuspGamma21 g w) • taylor (-m) (insertAt g (-m) (l.val,v,r.val)) := by
  calc
    _ = _ := ordinarySignOnTrueFiber21 W l r site (actualOrdinaryCOSSourceOp21 W v pv)
    _ = _ := by
      have middle : mixed H S T
          ((-(koszulSign k (cosDesuspGamma21 g v))) • (actualOrdinaryCOSSourceOp21 W v pv).val) =
          -(m v) := by
        rw [map_smul,actualOrdinaryCOSSourceOp_coordinates21,smul_smul,neg_mul,
          ordinaryUnitPhaseSquare21,neg_one_smul]
      rw [actualOrdinaryCOS_pastedOuterTaylor_native21,middle]
      change _ = koszulSign k (cosDesuspGamma21 g w) •
        taylor (-m) (koszulSign k (degree g l.val) • ((word l.val * letter (-(m v))) * word r.val))
      rw [map_smul]

/-- Ordinary observable of the unique chosen subword and its true
endpoints. The zero outside the enumerated list is never used. -/
def actualOrdinaryCOS_13Term21 (W : Objectwise H g u m) {I J : O} {w : List A}
    (pw : H.Path I J w) (site : List A × List A × List A) : Letters k A := by
  classical
  let l := site.1
  let v := site.2.1
  let r := site.2.2
  exact if hs : (l,v,r) ∈ insertionSites w then by
      have full : H.Path I J (l++(v++r)) := by
        rw [←(mem_insertionSites.mp hs).1] at pw
        simpa only [List.append_assoc] using pw
      let S := (cut full).choose
      let pL : H.Path I S l := (cut full).choose_spec.1
      let pVR : H.Path S J (v++r) := (cut full).choose_spec.2
      let T := (cut pVR).choose
      let pV : H.Path S T v := (cut pVR).choose_spec.1
      let pR : H.Path T J r := (cut pVR).choose_spec.2
      exact koszulSign k (actualCOS_ordinaryAssocExp21 g l v r) •
        actualOrdinaryCOS_outerInsertion21 W ⟨l,pL⟩ ⟨r,pR⟩ (actualOrdinaryCOSSourceOp21 W v pV).val
    else 0

/-- COS (1.3) itself on every genuine input word. The proof expands each
of its ordinary nested compositions using the actual site calculation;
only then is the existing Minimal.square used, once, via corestriction. -/
theorem actualOrdinaryCOS_original_1_3_on_path21 (W : Objectwise H g u m) {I J : O}
    {w : List A} (pw : H.Path I J w) :
    ((insertionSites w).map (actualOrdinaryCOS_13Term21 W pw)).sum = 0 := by
  classical
  let D := koszulSign k (cosDesuspGamma21 g w) • taylor (-m)
  have one (q : List A × List A × List A) (hq : q ∈ insertionSites w) :
      actualOrdinaryCOS_13Term21 W pw q = D (insertAt g (-m) q) := by
    rcases q with ⟨l,v,r⟩
    unfold actualOrdinaryCOS_13Term21
    simp only [dif_pos hq]
    apply actualOrdinaryCOS_paperStasheffSite21 W _ _ _ hq
  have terms (qs : List (List A × List A × List A)) (good : ∀ q ∈ qs, q ∈ insertionSites w) :
      qs.map (actualOrdinaryCOS_13Term21 W pw) = qs.map (fun q => D (insertAt g (-m) q)) := by
    exact List.map_congr_left (fun q hq => one q (good q hq))
  have hc := LinearMap.congr_fun (BarNormalizedDefect.corestrict_insertion g (-m))
    (insertionBar g (-m) (word w))
  change corestrict (insertionBar g (-m) (insertionBar g (-m) (word w))) =
    taylor (-m) (insertionBar g (-m) (word w)) at hc
  have sq : insertionBar g (-m) (insertionBar g (-m) (word w)) = 0 := by
    simpa only [signed_insert,LinearMap.neg_apply,map_neg,neg_neg] using W.minimal.square w
  rw [sq,map_zero] at hc
  calc
    _ = ((insertionSites w).map (fun q => D (insertAt g (-m) q))).sum :=
      congrArg List.sum (terms _ (fun _ h => h))
    _ = D (insertionBar g (-m) (word w)) := by
      rw [insertionBar_word,map_list_sum,List.map_map]
      rfl
    _ = 0 := by
      change koszulSign k _ • taylor (-m) (insertionBar g (-m) (word w)) = 0
      rw [←hc,smul_zero]

#print axioms actualOrdinaryCOS_paperStasheffSite21
#print axioms actualOrdinaryCOS_original_1_3_on_path21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end