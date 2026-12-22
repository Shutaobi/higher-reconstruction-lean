import HigherReconstruction.PaperJoins.Sec025COSExternalTypedCoproductRead
import HigherReconstruction.PaperJoins.Sec025COSGenuinePositiveBarInsertionRead

/-! Suffix after the genuine positive-bar and two-cogenerator readers.
The external datum is ONE objectwise family ρ on actual positive bar Homs.
Chain, coalgebra, and Taylor are the three distinct laws/reads of this
same physical functor; no UnitData, native Rows, whole-word native output
or grid quasi-isomorphism is hypothesised. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open PointRecovery PointRecovery.Morita BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
variable {k A B O : Type} [Field k]

abbrev PhysicalPositiveRho21 (k : Type) [Field k] (H : Incidence A O) (G : Incidence B O) :=
  ∀ i j : O, (OriginalPositivePath21 H i j →₀ k) →ₗ[k] (OriginalPositivePath21 G i j →₀ k)

/-- Total spelling used only inside native lists of splits; its empty value
is zero (not a global unit). Every other use in the proof is on a genuine
subpath of the fixed original input. -/
def actualCOSPhysicalOutput21 (H : Incidence A O) (G : Incidence B O)
    (rho : PhysicalPositiveRho21 k H G) (w : List A) : Words k B :=
  if e : ∃ i j, H.Path i j w ∧ w ≠ [] then
    originalPositiveIntoWords21 k G e.choose e.choose_spec.choose
      (rho e.choose e.choose_spec.choose (Finsupp.single ⟨w,e.choose_spec.choose_spec⟩ 1))
  else 0

theorem actualCOSPhysicalOutput_on21 (H : Incidence A O) (G : Incidence B O)
    (rho : PhysicalPositiveRho21 k H G) {i j : O} {w : List A} (p : H.Path i j w) (ne : w ≠ []) :
    actualCOSPhysicalOutput21 H G rho w = originalPositiveIntoWords21 k G i j
      (rho i j (Finsupp.single ⟨w,p,ne⟩ 1)) := by
  have e : ∃ i j, H.Path i j w ∧ w ≠ [] := ⟨i,j,p,ne⟩
  rw [actualCOSPhysicalOutput21,dif_pos e]
  obtain ⟨h₁,h₂⟩ := ends p e.choose_spec.choose_spec.1 ne
  subst i
  subst j
  rfl

private theorem physicalBasis21 {V Y : Type} [AddCommMonoid Y] [Module k Y]
    (L R : (V →₀ k) →ₗ[k] Y) (a : ∀ v, L (Finsupp.single v 1) = R (Finsupp.single v 1)) :
    L = R := by
  apply Finsupp.lhom_ext
  intro v c
  have h : Finsupp.single v c = c • Finsupp.single v (1:k) := by simp
  rw [h]
  simpa only [map_smul] using congrArg (fun y : Y => c • y) (a v)

variable {C : Category.{0,0,1} k} {objects : O → C.Obj}

/-- This is the actual incidence of the chosen dg target, not an extra
mixed-envelope hypothesis. The dg grid has just a differential and the
product of composable basis elements. -/
theorem actualCOS_original_grid_raw_typed21 (D : Grid C objects) : IncidenceRow D.inc D.inc D.raw := by
  intro w i j path z hz
  match w with
  | [] => simp [Grid.raw] at hz
  | [⟨(a,b,p),v⟩] =>
    let q : D.inc.Path a b [⟨(a,b,p),v⟩] := .cons rfl rfl (.nil _)
    obtain ⟨ha,hb⟩ := ends q path (by simp)
    have e := placed_grid D ((C.dg.hom (objects b) (objects a)).d p (D.basis a b p v)) z hz
    exact ⟨(congrArg Prod.fst e).trans ha,(congrArg (fun s : O × O × ℤ => s.2.1) e).trans hb⟩
  | [⟨(a,b,p),v⟩,⟨(c,d,t),v'⟩] =>
    by_cases ce : c = b
    · subst c
      let q : D.inc.Path a d [⟨(a,b,p),v⟩,⟨(b,d,t),v'⟩] :=
        .cons rfl rfl (.cons rfl rfl (.nil _))
      obtain ⟨ha,hd⟩ := ends q path (by simp)
      let y := C.dg.m (show p+t=p+t from rfl) (D.basis a b p v) (D.basis b d t v')
      have hsz : z ∈ (koszulSign k (p-1) • D.put a d (p+t) y).support := by
        simpa only [Grid.raw,Grid.prodAt,dif_pos rfl,y] using hz
      have hput : z ∈ (D.put a d (p+t) y).support := by
        apply Finsupp.mem_support_iff.mpr
        intro ez
        exact (Finsupp.mem_support_iff.mp hsz) (by rw [Finsupp.smul_apply,ez,smul_zero])
      have e := placed_grid D y z hput
      exact ⟨(congrArg Prod.fst e).trans ha,(congrArg (fun s : O × O × ℤ => s.2.1) e).trans hd⟩
    · simp [Grid.raw,Grid.prodAt,ce] at hz
  | _::_::_::_ => simp [Grid.raw] at hz

/-- Derive the actual adapter's dg field from the original POSITIVE dg-coalgebra
functor. The external coproduct is valued in the genuine direct sum over
intermediate objects. Neither the chain nor the coproduct equation compares
the external functor to uncoloured native expand. -/
theorem actualCOS_dg_from_same_vertexwise_codata21 {H : Incidence A O} {g : A → ℤ}
    {u : O → A} {m : Ops k A} (D : Grid C objects) (W : Objectwise H g u m)
    (f : HomRows H g C objects) (rho : PhysicalPositiveRho21 k H D.inc)
    (first : ∀ {i j : O} {w : List A}, H.Path i j w → w ≠ [] →
      corestrict (actualCOSPhysicalOutput21 H D.inc rho w) = encode D f w)
    (chain : ∀ i j, (rho i j).comp (actualPositiveSignedBar21 H g m i j) =
      (actualPositiveSignedBar21 D.inc D.g D.raw i j).comp (rho i j))
    (coal : ∀ i j, (actualCOSColoredCoproduct21 k D.inc i j).comp (rho i j) =
      (actualCOSColoredCutMap21 H D.inc rho i j).comp (actualCOSColoredCoproduct21 k H i j))
    {i j : O} {w : List A} (p : H.Path i j w) (ne : w ≠ []) :
    expand (encode D f) (insertionBar g (-m) (word w)) =
      insertionBar D.g (-D.raw) (expand (encode D f) (word w)) := by
  let R := actualCOSPhysicalOutput21 H D.inc rho
  let F := encode D f
  have firstLinear (i j : O) :
      (((corestrict : Words k D.Key →ₗ[k] Letters k D.Key).comp
        (originalPositiveIntoWords21 k D.inc i j)).comp (rho i j)) =
      (taylor F).comp (originalPositiveIntoWords21 k H i j) := by
    apply physicalBasis21
    intro v
    change corestrict (originalPositiveIntoWords21 k D.inc i j (rho i j (Finsupp.single v 1))) =
      taylor F (originalPositiveIntoWords21 k H i j (Finsupp.single v 1))
    rw [originalPositiveIntoWords_atom21,←actualCOSPhysicalOutput_on21 H D.inc rho v.property.1 v.property.2]
    cases e : v.val with
    | nil => exact (v.property.2 e).elim
    | cons h t =>
      have hr := first v.property.1 v.property.2
      rw [e] at hr
      exact hr.trans (taylor_word F (h::t)).symm
  apply actualCOS_signedCogenerator_to_gridDG21 D W f _ p ne
  intro i j w pw nw
  let S := originalPositiveIntoWords21 k H i j
  let T := originalPositiveIntoWords21 k D.inc i j
  let a : OriginalPositivePath21 H i j := ⟨w,pw,nw⟩
  let x : OriginalPositivePath21 H i j →₀ k := Finsupp.single a 1
  let bS := actualPositiveSignedBar21 H g m i j
  let bT := actualPositiveSignedBar21 D.inc D.g D.raw i j
  have aS : S (bS x) = insertionBar g (-m) (word w) :=
    actualPositiveSignedBar_read21 W.typed a
  have aR : T (rho i j x) = R w := (actualCOSPhysicalOutput_on21 H D.inc rho pw nw).symm
  have hOne := firstLinear i j
  have hTarget : T.comp bT = (insertionBar D.g (-D.raw)).comp T := by
    apply physicalBasis21
    intro v
    exact (actualPositiveSignedBar_read21
      (g:=D.g) (m:=D.raw) (fun pv b hb => actualCOS_original_grid_raw_typed21 D pv b hb) v).trans
        (congrArg (insertionBar D.g (-D.raw))
          (originalPositiveIntoWords_atom21 (k:=k) D.inc i j v).symm)
  have cutRead0 := actualCOS_original_typed_coproduct_supplies_two_read21 H D.inc F rho
    (fun i j v => LinearMap.congr_fun (firstLinear i j) v) coal i j x
  have sx : S x = word w := originalPositiveIntoWords_atom21 (k:=k) H i j a
  have cutRead : actualCOSTwoCogenerators21 k D.Key (R w) =
      actualCOSTwoCogenerators21 k D.Key (expand F (word w)) := by
    calc
      _ = actualCOSTwoCogenerators21 k D.Key (T (rho i j x)) := congrArg _ aR.symm
      _ = actualCOSTwoCogenerators21 k D.Key (expand F (S x)) := cutRead0
      _ = _ := congrArg (fun y => actualCOSTwoCogenerators21 k D.Key (expand F y)) sx
  have oneRead : corestrict (R w) = corestrict (expand F (word w)) := by
    have e : corestrict (expand F (word w)) = taylor F (word w) :=
      LinearMap.congr_fun (BarVariation.corestrict_expand F) (word w)
    cases w with
    | nil => exact (nw rfl).elim
    | cons h t => exact (first pw nw).trans ((taylor_word F _).symm.trans e.symm)
  calc
    taylor F (insertionBar g (-m) (word w)) = taylor F (S (bS x)) := congrArg (taylor F) aS.symm
    _ = corestrict (T (rho i j (bS x))) := (LinearMap.congr_fun hOne (bS x)).symm
    _ = corestrict (T (bT (rho i j x))) := congrArg (fun z => corestrict (T z)) (LinearMap.congr_fun (chain i j) x)
    _ = corestrict (insertionBar D.g (-D.raw) (T (rho i j x))) :=
      congrArg corestrict (LinearMap.congr_fun hTarget (rho i j x))
    _ = taylor (-D.raw) (T (rho i j x)) :=
      LinearMap.congr_fun (BarNormalizedDefect.corestrict_insertion D.g (-D.raw)) _
    _ = taylor (-D.raw) (R w) := congrArg (taylor (-D.raw)) aR
    _ = taylor (-D.raw) (expand F (word w)) :=
      actualCOSGridSignedTaylor_eq_of_one_two21 D oneRead cutRead

#print axioms actualCOS_original_grid_raw_typed21
#print axioms actualCOS_dg_from_same_vertexwise_codata21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end