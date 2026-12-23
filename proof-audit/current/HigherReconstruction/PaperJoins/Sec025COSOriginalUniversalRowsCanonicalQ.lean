import HigherReconstruction.PaperJoins.Sec025COSOriginalHomRowsStrictUnits
import HigherReconstruction.PaperJoins.Sec025COSGenuinePositiveBarInsertionRead
import HigherReconstruction.PaperJoins.Sec025COSUnitDataFromSingleExternalBarMap
import HigherReconstruction.PaperJoins.Sec025COSExternalBlockMuPlusDeltaSameQ
import HigherReconstruction.PaperJoins.Sec025COSDJOriginalTripleMembership



/-! The TRUE source side of Rows, on an arbitrary original (not necessarily
homogeneous after taking a linear combination of paths) physical input.
The map G encodes each macro in its own degree of the named U quotient.
It is not required to descend to the ungraded quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open PointRecovery.Morita Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

def actualRowBlockLift39 (k : Type) [Field k] (H : Incidence A O) (i j : O) :
    ActualPositiveHom21 k H i j →ₗ[k] (Macro H i j →₀ k) :=
  Finsupp.lmapDomain k k (fun a : OriginalPositivePath21 H i j => block a.val a.property.1 a.property.2)

def actualRowMacroPiece39 (W : Objectwise H g u m) {i j : O} (P : Macro H i j) :
    originalCobarSlice21 W i j (macroIntDegree21 g P) := by
  refine ⟨cls W P, Finsupp.single P (1:k),?_,rfl⟩
  exact Finsupp.single_mem_supported k (1:k) (show macroIntDegree21 g P = macroIntDegree21 g P from rfl)

def actualRowMacroGrid39 (W : Objectwise H g u m) (i j : O) :
    (Macro H i j →₀ k) →ₗ[k] Letters k (originalCobarChosenGrid21 W).Key :=
  Finsupp.linearCombination k (fun P : Macro H i j =>
    (originalCobarChosenGrid21 W).put i j (macroIntDegree21 g P) (actualRowMacroPiece39 W P))

theorem actualRowPut_congr39 (W : Objectwise H g u m) {i j : O} {n l : ℤ} (e : n=l)
    (x : originalCobarSlice21 W i j n) (y : originalCobarSlice21 W i j l)
    (h : x.val=y.val) :
    (originalCobarChosenGrid21 W).put i j n x = (originalCobarChosenGrid21 W).put i j l y := by
  subst l
  exact congrArg ((originalCobarChosenGrid21 W).put i j n) (Subtype.ext h)

theorem actualRowMacroGrid_block39 (W : Objectwise H g u m) {i j : O} (w : OriginalPositivePath21 H i j) :
    actualRowMacroGrid39 W i j (Finsupp.single (block w.val w.property.1 w.property.2) 1) =
      encode (originalCobarChosenGrid21 W) (originalCobarHomRows21 W) w.val := by
  rw [actualRowMacroGrid39,Finsupp.linearCombination_single,one_smul,
    encode_on (originalCobarChosenGrid21 W) (originalCobarHomRows21 W) w.property.1 w.property.2]
  refine actualRowPut_congr39 W ?_ _ _ rfl
  change degree (fun b : List A => degree g b+1) [w.val] = degree g w.val+1
  simp [degree]

/-- On the empty word this uses the zero extension of the actual HomRows. -/
theorem actualRowTaylorWord39 (W : Objectwise H g u m) (w : List A) :
    taylor (encode (originalCobarChosenGrid21 W) (originalCobarHomRows21 W)) (word w) =
      encode (originalCobarChosenGrid21 W) (originalCobarHomRows21 W) w := by
  cases w with
  | nil => simpa [encode] using
      (taylor_word (encode (originalCobarChosenGrid21 W) (originalCobarHomRows21 W)) ([] : List A))
  | cons a r => exact taylor_word _ _

/-- No independent Taylor table: this is the map taylor of the actual, published
HomRows. The identity holds on arbitrary linear combinations of genuine paths. -/
theorem actualRowAllPositiveTaylor39 (W : Objectwise H g u m) (i j : O) :
    (taylor (encode (originalCobarChosenGrid21 W) (originalCobarHomRows21 W))).comp
      (originalPositiveIntoWords21 k H i j) =
    (actualRowMacroGrid39 W i j).comp (actualRowBlockLift39 k H i j) := by
  apply Finsupp.lhom_ext
  intro a c
  have sm : Finsupp.single a c = c • Finsupp.single a (1:k) := by simp
  rw [sm,map_smul,map_smul]
  apply congrArg (fun y : Letters k (originalCobarChosenGrid21 W).Key => c • y)
  change taylor _ (originalPositiveIntoWords21 k H i j (Finsupp.single a 1)) =
    actualRowMacroGrid39 W i j (Finsupp.mapDomain
      (fun z : OriginalPositivePath21 H i j => block z.val z.property.1 z.property.2) (Finsupp.single a 1))
  rw [originalPositiveIntoWords_atom21,actualRowTaylorWord39,Finsupp.mapDomain_single]
  exact (actualRowMacroGrid_block39 W a).symm

def actualRowInsertionLift39 {i j : O} (_W : Objectwise H g u m) (w : OriginalPositivePath21 H i j) :
    Macro H i j →₀ k :=
  actualRowBlockLift39 k H i j (-(actualPositiveSignedBar21 H g m i j (Finsupp.single w 1)))

theorem actualRowPositiveInsertion_read39 (W : Objectwise H g u m) {i j : O} (w : OriginalPositivePath21 H i j) :
    originalPositiveIntoWords21 k H i j (-(actualPositiveSignedBar21 H g m i j (Finsupp.single w 1))) =
      insertionBar g m (word w.val) := by
  have typed : ∀ {v i j}, H.Path i j v → ∀ a ∈ (m v).support, H.source a=i ∧ H.target a=j :=
    fun p a h => W.typed p a h
  rw [map_neg,actualPositiveSignedBar_read21 typed,signed_insert,LinearMap.neg_apply,neg_neg]

/-- Every original insertion site, including all arities, in the original
h-linear Hom grid. The reflected physical bar is the one already known to
land on the same i,j; there is no added incidence hypothesis. -/
theorem actualRowAllSites_grid39 (W : Objectwise H g u m) {i j : O} (w : OriginalPositivePath21 H i j) :
    taylor (encode (originalCobarChosenGrid21 W) (originalCobarHomRows21 W))
      (insertionBar g m (word w.val)) = actualRowMacroGrid39 W i j (actualRowInsertionLift39 W w) := by
  rw [←actualRowPositiveInsertion_read39 W w]
  exact LinearMap.congr_fun (actualRowAllPositiveTaylor39 W i j) _

#print axioms actualRowAllPositiveTaylor39
#print axioms actualRowAllSites_grid39
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! Successor to the original all-site Rows source. Import additionally
HigherReconstruction.PaperJoins.Sec025COSUnitDataFromSingleExternalBarMap and
HigherReconstruction.PaperJoins.Sec025COSExternalBlockMuPlusDeltaSameQ.
This isolates the other side of Rows, with the same binary operation in
the actual quotient category. It is not a hypothesis about a functor. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open PointRecovery PointRecovery.Morita Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap COSLift
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

def actualRowPairLift39 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ)
    (i j : O) (l r : List A) : Macro H i j →₀ k :=
  if nl : l=[] then 0 else if nr : r=[] then 0 else
  if ep : ∃ t, H.Path i t l ∧ H.Path t j r then
    koszulSign k (degree g l) • Finsupp.single
      (paste (block l ep.choose_spec.1 nl) (block r ep.choose_spec.2 nr)) 1
  else 0

def actualRowCutsLift39 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ)
    {i j : O} (w : OriginalPositivePath21 H i j) : Macro H i j →₀ k :=
  ((splits w.val).map (fun p => actualRowPairLift39 k H g i j p.1 p.2)).sum

theorem actualRowPaste_cls39 (W : Objectwise H g u m) {i t j : O}
    (P : Macro H i t) (Q : Macro H t j) :
    actualOriginalQuotPaste21 W i t j (cls W P) (cls W Q) = cls W (paste P Q) := by
  change actualOriginalQuotPaste21 W i t j
    ((unitSpan W i t).mkQ (Finsupp.single P 1)) ((unitSpan W t j).mkQ (Finsupp.single Q 1)) = _
  rw [actualOriginalQuotPaste_mk21]
  change (unitSpan W i j).mkQ (actualPasteLinear21 k H i t j (Finsupp.single P 1) (Finsupp.single Q 1)) =
    (unitSpan W i j).mkQ (Finsupp.single (paste P Q) 1)
  exact congrArg (unitSpan W i j).mkQ (by
    change ((Finsupp.linearCombination k
      (fun U : Macro H i t => Finsupp.lmapDomain k k (fun V : Macro H t j => paste U V)))
        (Finsupp.single P 1)) (Finsupp.single Q 1) = _
    rw [Finsupp.linearCombination_single,one_smul,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single])

/-- For every genuine cut the original signed Grid.product is the same
graded two-block cobar monomial; the two empty cuts contribute zero. -/
theorem actualRowPair_grid39 (W : Objectwise H g u m) {i j : O} (l r : List A)
    (hp : H.Path i j (l++r)) :
    let D := originalCobarChosenGrid21 W
    let F := encode D (originalCobarHomRows21 W)
    actualRowMacroGrid39 W i j (actualRowPairLift39 k H g i j l r) =
      Rectifier.pair D.raw (F l) (F r) := by
  let D := originalCobarChosenGrid21 W
  let f := originalCobarHomRows21 W
  change actualRowMacroGrid39 W i j (actualRowPairLift39 k H g i j l r) =
    Rectifier.pair D.raw (encode D f l) (encode D f r)
  by_cases nl : l=[]
  · subst l
    simp [actualRowPairLift39,encode]
  by_cases nr : r=[]
  · subst r
    simp [actualRowPairLift39,nl,encode]
  have ep := cut hp
  let t := ep.choose
  let P := block l ep.choose_spec.1 nl
  let Q := block r ep.choose_spec.2 nr
  rw [actualRowPairLift39,dif_neg nl,dif_neg nr,dif_pos ep,map_smul,
    actualRowMacroGrid39,Finsupp.linearCombination_single,one_smul,
    encode_on D f ep.choose_spec.1 nl,encode_on D f ep.choose_spec.2 nr,D.product,add_sub_cancel_right]
  apply congrArg (fun x : Letters k D.Key => koszulSign k (degree g l) • x)
  refine actualRowPut_congr39 W ?_ _ _ ?_
  · change degree (fun b : List A => degree g b+1) [l,r] = (degree g l+1)+(degree g r+1)
    simp [degree]
  · exact (actualRowPaste_cls39 W P Q).symm

/-- The two genuine cogenerator theorem and coalgebra law of native expand
evaluate the binary part on EXACTLY the true finite split roster. No law
for the unknown submitted ρ occurs on the assumption side. -/
theorem actualRowGridTaylor_allCuts39 (W : Objectwise H g u m) {i j : O}
    (w : OriginalPositivePath21 H i j) :
    let D := originalCobarChosenGrid21 W
    let F := encode D (originalCobarHomRows21 W)
    taylor D.raw (expand F (word w.val)) =
      unary D.raw (F w.val) + actualRowMacroGrid39 W i j (actualRowCutsLift39 k H g w) := by
  let D := originalCobarChosenGrid21 W
  let F := encode D (originalCobarHomRows21 W)
  let G := actualRowMacroGrid39 W i j
  have h1 : corestrict (expand F (word w.val)) = F w.val :=
    (LinearMap.congr_fun (BarVariation.corestrict_expand F) (word w.val)).trans (actualRowTaylorWord39 W w.val)
  have each (p : List A × List A) (hp : p ∈ splits w.val) :
      (TensorProduct.lift (Rectifier.pair D.raw))
        (TensorProduct.map (taylor F) (taylor F) (word p.1 ⊗ₜ[k] word p.2)) =
      G (actualRowPairLift39 k H g i j p.1 p.2) := by
    rw [TensorProduct.map_tmul,TensorProduct.lift.tmul,actualRowTaylorWord39,actualRowTaylorWord39]
    exact (actualRowPair_grid39 W _ _ ((mem_splits.mp hp).symm ▸ w.property.1)).symm
  have h2 : (TensorProduct.lift (Rectifier.pair D.raw))
      (actualCOSTwoCogenerators21 k D.Key (expand F (word w.val))) =
      G (actualRowCutsLift39 k H g w) := by
    rw [actualCOSTwoCogenerators_expand21,deconcat_word]
    simpa only [actualRowCutsLift39,map_list_sum,List.map_map,Function.comp_def] using
      congrArg List.sum (List.map_congr_left each)
  change taylor D.raw (expand F (word w.val)) = _
  rw [actualCOSGridTaylor_linear_binary21,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,h1,h2]

#print axioms actualRowPair_grid39
#print axioms actualRowGridTaylor_allCuts39
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! Follows Rows A/B with the formal Sec025COSExternalBlockMuPlusDeltaSameQ.
An equality in the ORIGINAL free, fixed-ends Hom, not only its quotient.
One native minus sign is removed by A.actualRowPositiveInsertion_read39.
No graded comparison, extra bar chain or closed/acyclicity hypothesis. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open PointRecovery.Morita Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift COSLift.SelectedBarTransport21
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private theorem rowBareSingle39 {J : ℤ → Type} (e : A → Sigma J) {i j : O} (P : Macro H i j) :
    bareLinear k e i j (Finsupp.single P 1) = bareRead k e P := by
  change (Finsupp.linearCombination k (fun Z : Macro H i j => bareRead k e Z)) (Finsupp.single P 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

private theorem rowRenameAtom39 {J : ℤ → Type} (e : A → Sigma J) (v : List A) :
    renameWords k e (word v) = word (v.map e) := by
  change Finsupp.linearCombination k _ (Finsupp.single (FreeMonoid.ofList v) 1) = _
  rw [Finsupp.linearCombination_single,one_smul]
  rfl

/-- External/regraded one-block reading commutes with the true typed
one-block lift on all linear combinations of the original positive paths. -/
private theorem rowBareBlock_map39 {J : ℤ → Type} (e : A → Sigma J) (i j : O) :
    (bareLinear (H:=H) k e i j).comp (actualRowBlockLift39 k H i j) =
      (bareCobOneBlockLinear21 k).comp ((renameWords k e).comp (originalPositiveIntoWords21 k H i j)) := by
  apply Finsupp.lhom_ext
  intro a c
  have sm : Finsupp.single a c = c • Finsupp.single a (1:k) := by simp
  rw [sm,map_smul,map_smul]
  apply congrArg (fun z : RawBlockAlgebra21 k J => c • z)
  change bareLinear k e i j (Finsupp.mapDomain
    (fun x : OriginalPositivePath21 H i j => block x.val x.property.1 x.property.2) (Finsupp.single a 1)) =
    bareCobOneBlockLinear21 k (renameWords k e (originalPositiveIntoWords21 k H i j (Finsupp.single a 1)))
  rw [Finsupp.mapDomain_single,rowBareSingle39,bareRead_block21,
    originalPositiveIntoWords_atom21,rowRenameAtom39,bareCobOneBlockLinear_word21]

theorem actualRowAllSites_bare39 (W : Objectwise H g u m) {J : ℤ → Type} (e : A ≃ Sigma J)
    (hj : ∀ a, susp J (e a) = g a) {i j : O} (w : OriginalPositivePath21 H i j) :
    let M : Ops k (Sigma J) := fun z => Finsupp.mapDomain e (m (z.map e.symm))
    bareLinear k e i j (actualRowInsertionLift39 W w) =
      bareCobOneBlockLinear21 k (insertionBar (susp J) M (word (w.val.map e))) := by
  let Z := -(actualPositiveSignedBar21 H g m i j (Finsupp.single w 1))
  have h := LinearMap.congr_fun (rowBareBlock_map39 (k:=k) (H:=H) e i j) Z
  change bareLinear k e i j (actualRowInsertionLift39 W w) =
    bareCobOneBlockLinear21 k (renameWords k e (originalPositiveIntoWords21 k H i j Z)) at h
  have hh := renameWords_insertion21 e g (susp J) hj m (word w.val)
  rw [rowRenameAtom39] at hh
  exact h.trans (congrArg (bareCobOneBlockLinear21 k)
    ((congrArg (renameWords k e) (actualRowPositiveInsertion_read39 W w)).trans hh.symm))

private theorem rowSplitsMap39 {A B : Type} (e : A → B) (w : List A) :
    splits (w.map e) = (splits w).map (fun p => (p.1.map e,p.2.map e)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons,splits,ih,List.map_map,Function.comp_def,List.map_nil]

private theorem rowMappedDegree39 {J : ℤ → Type} (e : A → Sigma J) (hj : ∀ a, susp J (e a)=g a)
    (w : List A) : degree (susp J) (w.map e) = degree g w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change susp J (e a) + degree (susp J) (w.map e) = g a + degree g w
    rw [hj,ih]

private theorem rowPair_bare39 {J : ℤ → Type} (e : A → Sigma J) (hj : ∀ a, susp J (e a)=g a)
    {i j : O} (l r : List A) (hp : H.Path i j (l++r)) :
    bareLinear k e i j (actualRowPairLift39 k H g i j l r) =
      bareCobSplit21 k (l.map e) (r.map e) := by
  by_cases nl : l=[]
  · subst l
    simp [actualRowPairLift39,bareCobSplit21,bareCobOneBlock21]
  by_cases nr : r=[]
  · subst r
    simp [actualRowPairLift39,nl,bareCobSplit21,bareCobOneBlock21]
  have ep := cut hp
  rw [actualRowPairLift39,dif_neg nl,dif_neg nr,dif_pos ep,map_smul,rowBareSingle39,
    bareRead_paste,bareRead_block21,bareRead_block21,bareCobSplit21,add_sub_cancel_right,rowMappedDegree39 e hj]

theorem actualRowAllCuts_bare39 {J : ℤ → Type} (e : A → Sigma J) (hj : ∀ a, susp J (e a)=g a)
    {i j : O} (w : OriginalPositivePath21 H i j) :
    bareLinear k e i j (actualRowCutsLift39 k H g w) =
      ((splits (w.val.map e)).map (fun p => bareCobSplit21 k p.1 p.2)).sum := by
  have each (p : List A × List A) (hs : p ∈ splits w.val) :
      bareLinear k e i j (actualRowPairLift39 k H g i j p.1 p.2) =
        bareCobSplit21 k (p.1.map e) (p.2.map e) :=
    rowPair_bare39 e hj _ _ ((mem_splits.mp hs).symm ▸ w.property.1)
  rw [rowSplitsMap39]
  simpa only [actualRowCutsLift39,map_list_sum,List.map_map,Function.comp_def] using
    congrArg List.sum (List.map_congr_left each)

/-- The genuine source-side insertion lift equals named d on the ACTUAL
one-block plus the proper ordered products. Injectivity is only claimed
at the specified Hom(i,j). The minus in the differential is canceled
once and only once; neither q nor any signed square is a premise. -/
theorem actualRowNamedLiftTwisting39 (W : Objectwise H g u m) {i j : O}
    (w : OriginalPositivePath21 H i j) :
    actualRowInsertionLift39 W w =
      originalCobarLiftD21 W i j (Finsupp.single (block w.val w.property.1 w.property.2) 1) +
        actualRowCutsLift39 k H g w := by
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun z => Finsupp.mapDomain e (m (z.map e.symm))
  let P := block w.val w.property.1 w.property.2
  let B := bareLinear (H:=H) k e i j
  have hj (a : A) : susp J (e a)=g a := by change g a+1-1=g a; omega
  have hne : w.val.map e ≠ [] := fun h => w.property.2 (List.map_eq_nil_iff.mp h)
  have hd : B (originalCobarLiftD21 W i j (Finsupp.single P 1)) =
      bareCobBlockDifferential21 M (w.val.map e) := by
    have h := (originalCobarQuotD_certificate21 W i j).1 (Finsupp.single P 1)
    change B (originalCobarLiftD21 W i j (Finsupp.single P 1)) =
      rawCobDifferential21 M (bareLinear k e i j (Finsupp.single P 1)) at h
    rw [rowBareSingle39] at h
    change B (originalCobarLiftD21 W i j (Finsupp.single P 1)) =
      rawCobDifferential21 M (bareRead k e (block w.val w.property.1 w.property.2)) at h
    rw [bareRead_block21,bareCobOneBlock21,dif_neg hne,rawCobDifferential_block21] at h
    exact h
  apply bareLinear_injective_at_fixed_Hom21 (H:=H) e i j
  change B (actualRowInsertionLift39 W w) =
    B (originalCobarLiftD21 W i j (Finsupp.single P 1) + actualRowCutsLift39 k H g w)
  rw [map_add,hd,actualRowAllSites_bare39 W e hj,actualRowAllCuts_bare39 e hj,bareCobBlockDifferential21]
  exact (sub_add_cancel _ _).symm

#print axioms actualRowAllSites_bare39
#print axioms actualRowAllCuts_bare39
#print axioms actualRowNamedLiftTwisting39
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! Final consumer of Rows A/B/C. No external theorem or comparison
hypothesis. This establishes Rows for the very theta on the strict
original C and G. It does not claim a homwise quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open PointRecovery.Morita Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

/-- A single true homogeneous macro combination can be packed once, after
mkQ. This is only a statement on its own grade; no unproved splitting of
the ungraded quotient, or choice of a linear complement, is used. -/
theorem actualRowMacroGrid_on_slice39 (W : Objectwise H g u m) {i j : O} (n : ℤ)
    (x : Macro H i j →₀ k) (hx : x ∈ originalSourceIntSlice21 (H:=H) k g i j n) :
    actualRowMacroGrid39 W i j x = (originalCobarChosenGrid21 W).put i j n
      (show originalCobarSlice21 W i j n from ⟨(unitSpan W i j).mkQ x,x,hx,rfl⟩) := by
  let S := {P : Macro H i j | macroIntDegree21 g P=n}
  let V := Finsupp.supported k k S
  let D := originalCobarChosenGrid21 W
  let K := unitSpan W i j
  let G := actualRowMacroGrid39 W i j
  let E : V ≃ₗ[k] (S →₀ k) := Finsupp.supportedEquivFinsupp S
  let q : V →ₗ[k] originalCobarSlice21 W i j n :=
    (K.mkQ.comp V.subtype).codRestrict _ (fun v => ⟨v.val,v.property,rfl⟩)
  have he : (G.comp V.subtype).comp E.symm.toLinearMap =
      ((D.put i j n).comp q).comp E.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro a c
    have sc : Finsupp.single a c=c • Finsupp.single a (1:k) := by simp
    rw [sc,map_smul,map_smul]
    apply congrArg (fun v : Letters k D.Key => c • v)
    let v := E.symm (Finsupp.single a 1)
    have hv : v.val=Finsupp.single a.val 1 :=
      Finsupp.supportedEquivFinsupp_symm_single (R:=k) S a (1:k)
    change G v.val = D.put i j n (q v)
    calc
      _ = G (Finsupp.single a.val 1) := congrArg G hv
      _ = D.put i j (macroIntDegree21 g a.val) (actualRowMacroPiece39 W a.val) := by
        change (Finsupp.linearCombination k _) (Finsupp.single a.val 1) = _
        rw [Finsupp.linearCombination_single,one_smul]
      _ = _ := actualRowPut_congr39 W a.property (actualRowMacroPiece39 W a.val) (q v) (congrArg K.mkQ hv.symm)
  let v : V := ⟨x,hx⟩
  have ht := LinearMap.congr_fun he (E v)
  change G (E.symm (E v)).val = D.put i j n (q (E.symm (E v))) at ht
  rw [E.symm_apply_apply] at ht
  exact ht

theorem actualRowGridUnary_named39 (W : Objectwise H g u m) {i j : O} (w : OriginalPositivePath21 H i j) :
    let D := originalCobarChosenGrid21 W
    unary D.raw (encode D (originalCobarHomRows21 W) w.val) =
      actualRowMacroGrid39 W i j
        (originalCobarLiftD21 W i j (Finsupp.single (block w.val w.property.1 w.property.2) 1)) := by
  let n := degree g w.val+1
  let P := block w.val w.property.1 w.property.2
  let x : Macro H i j →₀ k := Finsupp.single P 1
  let d := originalCobarLiftD21 W i j
  let D := originalCobarChosenGrid21 W
  let K := unitSpan W i j
  have hx : x ∈ originalSourceIntSlice21 (H:=H) k g i j n := by
    apply Finsupp.single_mem_supported k (1:k)
    change degree (fun b : List A => degree g b+1) [w.val] = degree g w.val+1
    simp [degree]
  have hd := actual_fixedHom_d_integer_of_read21 W i j d
    (originalCobarQuotD_certificate21 W i j).1 n x hx
  let y : originalCobarSlice21 W i j (n+1) := ⟨K.mkQ (d x), d x,hd,rfl⟩
  change unary D.raw (encode D (originalCobarHomRows21 W) w.val) = actualRowMacroGrid39 W i j (d x)
  rw [encode_on D (originalCobarHomRows21 W) w.property.1 w.property.2,D.differential]
  calc
    _ = D.put i j (n+1) y := by
      apply congrArg (D.put i j (n+1))
      apply Subtype.ext
      exact (originalCobarQuotD_certificate21 W i j).2.1 x
    _ = _ := (actualRowMacroGrid_on_slice39 W (n+1) (d x) hd).symm

/-- The literal, many-object, all-arity Rows assertion of LQProof on the
fixed W, the new strict target U, and its ACTUAL one-block HomRows. -/
theorem originalCobarUniversal_Rows39 (W : Objectwise H g u m) :
    Rows H g m (originalCobarChosenGrid21 W).raw
      (encode (originalCobarChosenGrid21 W) (originalCobarHomRows21 W)) := by
  intro i j v p ne
  let w : OriginalPositivePath21 H i j := ⟨v,p,ne⟩
  let D := originalCobarChosenGrid21 W
  let F := encode D (originalCobarHomRows21 W)
  let G := actualRowMacroGrid39 W i j
  calc
    taylor F (insertionBar g m (word v)) = G (actualRowInsertionLift39 W w) := actualRowAllSites_grid39 W w
    _ = G (originalCobarLiftD21 W i j (Finsupp.single (block v p ne) 1)) +
        G (actualRowCutsLift39 k H g w) := by rw [actualRowNamedLiftTwisting39 W w,map_add]
    _ = unary D.raw (F v) + G (actualRowCutsLift39 k H g w) :=
      congrArg (fun y : Letters k D.Key => y+G (actualRowCutsLift39 k H g w))
        (actualRowGridUnary_named39 W w).symm
    _ = taylor D.raw (expand F (word v)) := (actualRowGridTaylor_allCuts39 W w).symm

#print axioms actualRowMacroGrid_on_slice39
#print axioms actualRowGridUnary_named39
#print axioms originalCobarUniversal_Rows39
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end