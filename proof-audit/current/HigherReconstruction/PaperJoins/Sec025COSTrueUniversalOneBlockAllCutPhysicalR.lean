import HigherReconstruction.PaperJoins.Sec025COSExternalGenuineLayoutRhoTargetCoefficient
import HigherReconstruction.PaperJoins.Sec025COSActualQuotientDSquareInteger
/-! The chart `eta` below is only a degreewise change of coordinates on the
actual prescribed quotient, NOT a family of Taylor operations. Arbitrary
such charts do not assert chain/strict-unit/quasi laws. In the literal
COS target use its presentation chart; its external quasi conclusion is
for that target and that universal map only. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open PointRecovery.Morita Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical DirectSum TensorProduct
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
variable {C : Category.{0,0,1} k} {X : O → C.Obj}

abbrev actualUQuotPiece21 (W : Objectwise H g u m) (i j : O) (n : ℤ) :=
  (originalSourceIntSlice21 (H:=H) k g i j n).map (unitSpan W i j).mkQ

/-- The same class as actualCOSUniversalOneBlock21 at a basis path,
now in its genuine original homogeneous quotient, not merely a label. -/
def actualUOneBlockInDegree21 (W : Objectwise H g u m) {i j : O}
    (v : List A) (p : H.Path i j v) (ne : v ≠ []) : actualUQuotPiece21 W i j (degree g v+1) := by
  let B := block v p ne
  refine ⟨cls W B, Finsupp.single B (1:k), ?_, rfl⟩
  apply Finsupp.single_mem_supported k (1:k)
  change degree (fun b : List A => degree g b+1) [v] = degree g v+1
  simp [degree]

private abbrev actualUCutInCells21 (C : Category.{0,0,1} k) (X : O → C.Obj) (i j : O) :=
  Σ d : ActualCOSPositiveShape21 j,
    (actualOriginalGridCellTensor21 C X i d.val.1.1 d.val.1.2 d.val.2 : Type)

/- No free Taylor table: every factor is the prescribed quotient generator in
its real degree. eta only expresses the target in a degreewise Hom chart. -/
private def actualUOrderedCut21 (W : Objectwise H g u m)
    (eta : ∀ i j n, (actualUQuotPiece21 W i j n : Type) ≃ₗ[k] cell C X i j n) :
    ∀ (vs : List (List A)) (v : List A) (i j : O),
      H.Path i j (v ++ vs.flatten) → v ≠ [] → (∀ p ∈ vs, p ≠ []) → actualUCutInCells21 C X i j
  | [],v,i,j,hp,hv,_ =>
    ⟨⟨((j,degree g v+1),[]),rfl⟩,
      eta i j _ (actualUOneBlockInDegree21 W v (by simpa only [List.flatten_nil, List.append_nil] using hp) hv)⟩
  | p::vs,v,i,j,hp,hv,hn => by
    let hc : ∃ t, H.Path i t v ∧ H.Path t j (p ++ vs.flatten) := cut hp
    let t := hc.choose
    let b := eta i t _ (actualUOneBlockInDegree21 W v hc.choose_spec.1 hv)
    have hp' : p ≠ [] := hn p (List.mem_cons_self)
    have hn' : ∀ a ∈ vs, a ≠ [] := fun a ha => hn a (List.mem_cons_of_mem p ha)
    let tail := actualUOrderedCut21 W eta vs p t j hc.choose_spec.2 hp' hn'
    obtain ⟨⟨⟨⟨z,d⟩,s⟩,he⟩,y⟩ := tail
    exact ⟨⟨((t,degree g v+1),(z,d)::s),he⟩,b ⊗ₜ[k] y⟩

private def actualULicensedCut21 (W : Objectwise H g u m)
    (eta : ∀ i j n, (actualUQuotPiece21 W i j n : Type) ≃ₗ[k] cell C X i j n)
    {i j : O} (w : OriginalPositivePath21 H i j) (b : {vs // vs ∈ cuts w.val}) :
    actualUCutInCells21 C X i j := by
  obtain ⟨vs,hvs⟩ := b
  have hc := cut_blocks hvs
  cases vs with
  | nil => exact (w.property.2 hc.1.symm).elim
  | cons v vs =>
    have hp : H.Path i j ((v::vs).flatten) := hc.1.symm ▸ w.property.1
    exact actualUOrderedCut21 W eta vs v i j hp
      (hc.2 v List.mem_cons_self) (fun a ha => hc.2 a (List.mem_cons_of_mem v ha))

def actualUOneSummand21 (W : Objectwise H g u m)
    (eta : ∀ i j n, (actualUQuotPiece21 W i j n : Type) ≃ₗ[k] cell C X i j n)
    {i j : O} (w : OriginalPositivePath21 H i j) (b : {vs // vs ∈ cuts w.val}) :
    ActualCOSDGCellLayoutSum21 C X i j :=
  let z := actualULicensedCut21 W eta w b
  DirectSum.lof k (ActualCOSPositiveShape21 j) _ z.1 z.2

/-- The actual cofree all-partitions formula on genuine homogeneous layout
tensors, with one original local quotient class per block. It does not
transport a previously assumed coalgebra map or chain map. -/
def actualUAllCutLayoutRho21 (W : Objectwise H g u m)
    (eta : ∀ i j n, (actualUQuotPiece21 W i j n : Type) ≃ₗ[k] cell C X i j n) (i j : O) :
    ActualCOSSourceLayoutSum21 k H g i j →ₗ[k] ActualCOSDGCellLayoutSum21 C X i j :=
  (Finsupp.linearCombination k (fun w : OriginalPositivePath21 H i j =>
    ((cuts w.val).attach.map (actualUOneSummand21 W eta w)).sum)).comp
      (actualCOSAllShapeTensorPositive21 k H g i j).toLinearMap

def actualUAllCutPhysicalRho21 (W : Objectwise H g u m) (D : Grid C X)
    (eta : ∀ i j n, (actualUQuotPiece21 W i j n : Type) ≃ₗ[k] cell C X i j n) :
    PhysicalPositiveRho21 k H D.inc :=
  actualCOSPhysicalRhoOfExternalLayoutTensors21 H g D (actualUAllCutLayoutRho21 W eta)

/-- All ordered nonempty partitions on a genuine input tensor basis
element. No sign occurs between shifted output factors of degree zero. -/
theorem actualUAllCutLayout_on_original_tensor21 (W : Objectwise H g u m)
    (eta : ∀ i j n, (actualUQuotPiece21 W i j n : Type) ≃ₗ[k] cell C X i j n)
    {i j : O} (w : OriginalPositivePath21 H i j) :
    actualUAllCutLayoutRho21 W eta i j
        ((actualCOSAllShapeTensorPositive21 k H g i j).symm (Finsupp.single w 1)) =
      ((cuts w.val).attach.map (actualUOneSummand21 W eta w)).sum := by
  let E := actualCOSAllShapeTensorPositive21 k H g i j
  let f := fun a : OriginalPositivePath21 H i j =>
    ((cuts a.val).attach.map (actualUOneSummand21 W eta a)).sum
  change (Finsupp.linearCombination k f) (E (E.symm (Finsupp.single w 1))) = f w
  rw [E.apply_symm_apply,Finsupp.linearCombination_single,one_smul]

/-- This is the original physical map, built rather than supplied, at
every labeled word. Source and target retain all actual objects and degrees. -/
theorem actualUAllCutPhysical_on_word21 (W : Objectwise H g u m) (D : Grid C X)
    (eta : ∀ i j n, (actualUQuotPiece21 W i j n : Type) ≃ₗ[k] cell C X i j n)
    {i j : O} (w : OriginalPositivePath21 H i j) :
    actualUAllCutPhysicalRho21 W D eta i j (Finsupp.single w 1) =
      actualCOSGenuineDGLayoutToPositive21 D i j
        (((cuts w.val).attach.map (actualUOneSummand21 W eta w)).sum) :=
  congrArg (fun y => actualCOSGenuineDGLayoutToPositive21 D i j y)
    (actualUAllCutLayout_on_original_tensor21 W eta w)

/-- The only cut of a singleton is its actual degree-correct generator
in the target Hom. This is the component to which COS Prop. 3.5 applies. -/
theorem actualUAllCutLayout_singleton21 (W : Objectwise H g u m)
    (eta : ∀ i j n, (actualUQuotPiece21 W i j n : Type) ≃ₗ[k] cell C X i j n)
    {i j : O} (a : HomLabel H i j) :
    let w : OriginalPositivePath21 H i j :=
      ⟨[a.val],.cons a.property.1 a.property.2 (.nil j),List.cons_ne_nil _ _⟩
    let d : ActualCOSPositiveShape21 j := ⟨((j,degree g w.val+1),[]),rfl⟩
    actualUAllCutLayoutRho21 W eta i j
        ((actualCOSAllShapeTensorPositive21 k H g i j).symm (Finsupp.single w 1)) =
      DirectSum.lof k (ActualCOSPositiveShape21 j)
        (fun e => (actualOriginalGridCellTensor21 C X i e.val.1.1 e.val.1.2 e.val.2 : Type)) d
        (eta i j _ (actualUOneBlockInDegree21 W w.val w.property.1 w.property.2)) := by
  dsimp only
  exact (actualUAllCutLayout_on_original_tensor21 W eta _).trans (add_zero _)

#print axioms actualUOneBlockInDegree21
#print axioms actualUAllCutLayout_on_original_tensor21
#print axioms actualUAllCutPhysical_on_word21
#print axioms actualUAllCutLayout_singleton21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end