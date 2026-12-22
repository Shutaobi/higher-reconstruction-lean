import HigherReconstruction.XZReverseActions

/-!
# The reverse chain map on the full free outer bimodule

The outer basis is e_L^a [w] e_R^b, with the right factor expressed
in graded-opposite convention; d is extended by the Koszul sign.
Theorems apply to *all* families with fixed integer degree, not just
to coordinates selected for the two shuffle columns.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def ol (a : ℤ) : Outer k →ₗ[k] Outer k := linearCombination k
  (fun x => mu k a x.1 • elem (a+x.1) x.2.1 x.2.2)
def ort (b : ℤ) : Outer k →ₗ[k] Outer k := linearCombination k
  (fun x => sgn k (b*x.1) • mu k b x.2.2 • elem x.1 x.2.1 (b+x.2.2))
def barDiff : Outer k →ₗ[k] Outer k := linearCombination k
  (fun x => sgn k (x.1+x.2.2) • ol x.1 (ort x.2.2 (dBar (atom x.2.1))))

@[simp] theorem ol_elem (a p : ℤ) (w : List ℤ) (r : ℤ) :
    ol a (elem (k := k) p w r) = mu k a p • elem (a+p) w r := by simp [ol,elem]
@[simp] theorem ort_elem (b p : ℤ) (w : List ℤ) (r : ℤ) :
    ort b (elem (k := k) p w r) = sgn k (b*p) • mu k b r • elem p w (b+r) := by
  simp [ort,elem]
@[simp] theorem barDiff_elem (p : ℤ) (w : List ℤ) (r : ℤ) :
    barDiff (elem (k := k) p w r) = sgn k (p+r) • ol p (ort r (dBar (atom w))) := by
  simp [barDiff,elem]
@[simp] theorem outerRev_elem (p : ℤ) (w : List ℤ) (r : ℤ) :
    outerRev (elem (k := k) p w r) = actL p (deg w+r) (actR r (deg w) (back w)) := by
  simp [outerRev,elem]

theorem gr_ol (a : ℤ) {i : ℤ} {v : Outer k} (hv : Gr outerDeg i v) :
    Gr outerDeg (i+a) (ol a v) := by
  induction hv with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h h' => rw [map_add]; exact .add h h'
  | smul c _ h => rw [map_smul]; exact .smul c h
  | basis x h =>
    rcases x with ⟨p,w,r⟩
    change Gr _ _ (ol a (elem p w r))
    rw [ol_elem]
    exact .smul _ (.basis _ (by simp [outerDeg] at h ⊢; omega))

theorem gr_ort (b : ℤ) {i : ℤ} {v : Outer k} (hv : Gr outerDeg i v) :
    Gr outerDeg (i+b) (ort b v) := by
  induction hv with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h h' => rw [map_add]; exact .add h h'
  | smul c _ h => rw [map_smul]; exact .smul c h
  | basis x h =>
    rcases x with ⟨p,w,r⟩
    change Gr _ _ (ort b (elem p w r))
    rw [ort_elem]
    exact .smul _ (.smul _ (.basis _ (by simp [outerDeg] at h ⊢; omega)))

theorem gr_barDiff {i : ℤ} {v : Outer k} (hv : Gr outerDeg i v) :
    Gr outerDeg (i+1) (barDiff v) := by
  induction hv with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h h' => rw [map_add]; exact .add h h'
  | smul c _ h => rw [map_smul]; exact .smul c h
  | basis x h =>
    rcases x with ⟨p,w,r⟩
    change Gr _ _ (barDiff (elem p w r))
    rw [barDiff_elem]
    have he : i+1 = deg w+1+r+p := by simp [outerDeg] at h; omega
    rw [he]
    exact .smul _ (gr_ol _ (gr_ort _ (gr_dBar _)))

theorem reverse_left (a : ℤ) {i : ℤ} {v : Outer k} (hv : Gr outerDeg i v) :
    outerRev (ol a v) = actL a i (outerRev v) := by
  induction hv with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul c _ h => simp only [map_smul,h]
  | basis x h =>
    rcases x with ⟨p,w,r⟩
    have he : i=deg w + r+p := by simp [outerDeg] at h; omega
    change outerRev (ol a (elem p w r)) = actL a i (outerRev (elem p w r))
    rw [he,ol_elem,map_smul,outerRev_elem,outerRev_elem,actL_mul]

theorem reverse_right (a : ℤ) {i : ℤ} {v : Outer k} (hv : Gr outerDeg i v) :
    outerRev (ort a v) = actR a i (outerRev v) := by
  induction hv with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul c _ h => simp only [map_smul,h]
  | basis x h =>
    rcases x with ⟨p,w,r⟩
    have he : i=deg w + r+p := by simp [outerDeg] at h; omega
    change outerRev (ort a (elem p w r)) = actR a i (outerRev (elem p w r))
    rw [he,ort_elem,map_smul,map_smul,outerRev_elem,outerRev_elem,actRL,actR_mul,map_smul,
      show deg w + (a+r)=deg w+r+a by omega]

theorem reverse_bimodule_chain {i : ℤ} {v : Outer k} (hv : Gr outerDeg i v) :
    d i (outerRev v) = outerRev (barDiff v) := by
  induction hv with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul c _ h => simp only [map_smul,h]
  | basis x h =>
    rcases x with ⟨p,w,r⟩
    have he : i=deg w + r+p := by simp [outerDeg] at h; omega
    change d i (outerRev (elem p w r)) = outerRev (barDiff (elem p w r))
    have hy := gr_dBar (k := k) w
    rw [he,outerRev_elem,actL_d,actR_d,barDiff_elem,map_smul,map_smul,
      reverse_left p (gr_ort r hy),reverse_right r hy,← rev_chain,rev_atom,
      show deg w+r+1=deg w+1+r by omega,sgn_sum,mul_smul]

#print axioms gr_barDiff
#print axioms reverse_left
#print axioms reverse_right
#print axioms reverse_bimodule_chain
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
