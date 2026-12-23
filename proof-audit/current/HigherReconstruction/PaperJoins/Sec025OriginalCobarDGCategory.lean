import HigherReconstruction.PaperJoins.Sec025COSSameNamedCanonicalQRawSlicesLeibniz
import HigherReconstruction.PaperJoins.Sec025COSLocalUnitIntegerHomogeneous
import HigherReconstruction.DiagonalEnhancementRoute

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
open scoped BigOperators
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

abbrev originalCobarSlice21 (W : Objectwise H g u m) (i j : O) (p : ℤ) :=
  (originalSourceIntSlice21 (H:=H) k g i j p).map (unitSpan W i j).mkQ

/-- Fixed-Hom integers, not parity: the raw paste of two homogeneous finite sums. -/
private theorem rawPaste_mem21 (i j t : O) (p q : ℤ)
    (a : Macro H i j →₀ k) (b : Macro H j t →₀ k)
    (ha : a ∈ originalSourceIntSlice21 (H:=H) k g i j p)
    (hb : b ∈ originalSourceIntSlice21 (H:=H) k g j t q) :
    actualPasteLinear21 k H i j t a b ∈ originalSourceIntSlice21 (H:=H) k g i t (p+q) := by
  classical
  let F := actualPasteLinear21 k H i j t
  let S := originalSourceIntSlice21 (H:=H) k g i t (p+q)
  have splitA : (∑ x ∈ a.support, Finsupp.single x (a x)) = a := Finsupp.sum_single a
  have splitB : (∑ y ∈ b.support, Finsupp.single y (b y)) = b := Finsupp.sum_single b
  change F a b ∈ S
  have expandA : F a b = ∑ x ∈ a.support, F (Finsupp.single x (a x)) b := by
    calc
      F a b = F (∑ x ∈ a.support, Finsupp.single x (a x)) b := congrArg (fun a' => F a' b) splitA.symm
      _ = ∑ x ∈ a.support, F (Finsupp.single x (a x)) b := by rw [map_sum,LinearMap.sum_apply]
  rw [expandA]
  apply S.sum_mem
  intro x hx
  rw [← splitB] -- only replace the right input; keep the original support witnesses below
  rw [map_sum]
  apply S.sum_mem
  intro y hy
  have dx : macroIntDegree21 g x=p := (Finsupp.mem_supported k _).mp ha hx
  have dy : macroIntDegree21 g y=q := (Finsupp.mem_supported k _).mp hb hy
  have hxy : macroIntDegree21 g (paste x y)=p+q := by rw [macroIntDegree_paste21,dx,dy]
  have atom : F (Finsupp.single x (a x)) (Finsupp.single y (b y)) =
      (a x) • Finsupp.single (paste x y) (b y) := by
    change (Finsupp.linearCombination k (fun P : Macro H i j =>
        Finsupp.lmapDomain k k (fun Y : Macro H j t => paste P Y)) (Finsupp.single x (a x)))
        (Finsupp.single y (b y)) = _
    rw [Finsupp.linearCombination_single,LinearMap.smul_apply,Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
  rw [atom]
  exact S.smul_mem _ (Finsupp.single_mem_supported k _ hxy)

/-- Degree membership uses lifts only on this pair of inputs. -/
theorem originalCobarQuotPaste_mem21 (W : Objectwise H g u m) (i j t : O) (p q : ℤ)
    {x y} (hx : x ∈ originalCobarSlice21 W i j p) (hy : y ∈ originalCobarSlice21 W j t q) :
    actualOriginalQuotPaste21 W i j t x y ∈ originalCobarSlice21 W i t (p+q) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨_,rawPaste_mem21 i j t p q a b ha hb,(actualOriginalQuotPaste_mk21 W a b).symm⟩

theorem originalCobarEmpty_mem21 (W : Objectwise H g u m) (i : O) :
    cls W (empty H i) ∈ originalCobarSlice21 W i i 0 := by
  refine ⟨Finsupp.single (empty H i) 1,?_,rfl⟩
  exact Finsupp.single_mem_supported k _ (show macroIntDegree21 g (empty H i)=0 from rfl)

/-- Leibniz in degree zero applied to 1·1 forces the actual q(1)=0.
No second choice of differential, no division by two. -/
theorem originalCobarQuotD_empty21 (W : Objectwise H g u m) (i : O) :
    originalCobarQuotD21 W i i (cls W (empty H i))=0 := by
  let z := cls W (empty H i)
  let D := originalCobarQuotD21 W i i
  have h := originalCobarQuotD_signedPaste21 W i i i 0 z z (originalCobarEmpty_mem21 W i)
  change D (actualOriginalQuotPaste21 W i i i z z) =
    actualOriginalQuotPaste21 W i i i (D z) z + koszulSign k 0 • actualOriginalQuotPaste21 W i i i z (D z) at h
  rw [(actualOriginalQuotPaste_vertex_id21 W z).1,
      (actualOriginalQuotPaste_vertex_id21 W (D z)).2,
      (actualOriginalQuotPaste_vertex_id21 W (D z)).1] at h
  have h0 : koszulSign k 0=1 := by simp [koszulSign]
  rw [h0,one_smul] at h
  exact (add_left_cancel ((add_zero (D z)).trans h)).symm

def originalCobarCochain21 (W : Objectwise H g u m) (i j : O) : DiagonalTower.Cochain k where
  X n := originalCobarSlice21 W i j n
  d n := ((originalCobarQuotD21 W i j).comp (originalCobarSlice21 W i j n).subtype).codRestrict
    (originalCobarSlice21 W i j (n+1)) (fun x => (originalCobarQuotD_certificate21 W i j).2.2.2 n _ x.property)
  dd n x := by
    apply Subtype.ext
    exact LinearMap.congr_fun (originalCobarQuotD_certificate21 W i j).2.2.1 x.val

private def originalCobarSlicePaste21 (W : Objectwise H g u m) (i j t : O)
    (p q n : ℤ) (h : p+q=n) :
    originalCobarSlice21 W i j p →ₗ[k] originalCobarSlice21 W j t q →ₗ[k] originalCobarSlice21 W i t n where
  toFun x := ( ((actualOriginalQuotPaste21 W i j t x.val).comp
      (originalCobarSlice21 W j t q).subtype)).codRestrict (originalCobarSlice21 W i t n) (fun y =>
        h ▸ originalCobarQuotPaste_mem21 W i j t p q x.property y.property)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact congrArg (fun l => (l : _ →ₗ[k] _) z.val) ((actualOriginalQuotPaste21 W i j t).map_add x.val y.val)
  map_smul' r x := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact congrArg (fun l => (l : _ →ₗ[k] _) z.val) ((actualOriginalQuotPaste21 W i j t).map_smul r x.val)

/-- Native physical arrows in the book are read last object to first.
Thus Hom(a,b) has path indices (b,a). The first input of m keeps its
own signed Leibniz exponent; we do not commute the two arguments. -/
def originalCobarDGCategory21 (W : Objectwise H g u m) : PointRecovery.Morita.Category.{0,0,1} k where
  Obj := ULift.{1} O
  dg := {
    hom := fun a b => originalCobarCochain21 W b.down a.down
    id := fun a => ⟨cls W (empty H a.down),originalCobarEmpty_mem21 W a.down⟩
    m := fun {a b c} {p q n} e => originalCobarSlicePaste21 W c.down b.down a.down p q n e
    closed := fun a => Subtype.ext (originalCobarQuotD_empty21 W a.down)
    unit := by
      intro a b p x
      exact ⟨Subtype.ext (actualOriginalQuotPaste_vertex_id21 W x.val).1,
        Subtype.ext (actualOriginalQuotPaste_vertex_id21 W x.val).2⟩
    assoc := by
      intro a b c d p q r n t e h x y z
      exact Subtype.ext (actualOriginalQuotPaste_assoc21 W x.val y.val z.val)
    leibniz := by
      intro a b c p q n eq x y
      apply Subtype.ext
      have der := originalCobarQuotD_signedPaste21 W c.down b.down a.down p x.val y.val x.property
      by_cases hp : p%2=0
      · simp only [DiagonalWeights.twist,if_pos hp]
        simpa only [koszulSign,if_pos hp,one_smul] using der
      · simp only [DiagonalWeights.twist,if_neg hp]
        simpa only [koszulSign,if_neg hp,neg_one_smul] using der
  }

def originalCobarChosenGrid21 (W : Objectwise H g u m) :
    Grid (originalCobarDGCategory21 W) (fun i : O => ULift.up i) :=
  choose _ _

#print axioms originalCobarChosenGrid21
#print axioms originalCobarQuotPaste_mem21
#print axioms originalCobarQuotD_empty21
#print axioms originalCobarCochain21
#print axioms originalCobarDGCategory21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end
