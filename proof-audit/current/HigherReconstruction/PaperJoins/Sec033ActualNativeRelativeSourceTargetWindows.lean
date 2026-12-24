import HigherReconstruction.PaperJoins.Sec033ActualRestrictedNativeWindowOps
import HigherReconstruction.PaperJoins.Sec033ActualRelativeSourceTargetCompleteFilteredComplexes
import HigherReconstruction.PaperJoins.Sec031ActualAllSideDROps
import HigherReconstruction.HRFormsActualPair

/-! Actual finite relative windows are the images of the genuine eta-free
source and period-balanced target in their original finite quotients.
The existing quotient operations restrict to them. All dimensions of
the subsequent polynomial-form MC models therefore use the *same*
original coefficient spaces, not arbitrary chosen models. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.DiscChart
open scoped Classical
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

omit [Fintype I] in
def relativeSourcePosSubmodule33 (W : ℕ) (p : ℤ) : Submodule k (Weight.Pos k I W p) :=
  (Weight.etaFreeSpace33 (k:=k) (I:=I)).comap (Weight.space k I W p 1).subtype

omit [Fintype I] in
def relativeSourceWindow33 (W : ℕ) (p : ℤ) (m : ℕ) : Submodule k (Weight.Trunc k I W p m) :=
  (relativeSourcePosSubmodule33 (k:=k) (I:=I) W p).map (Weight.window k I W p m)

def actualRelativeSourceWindows33 (o : Weight.Labels I) (W : ℕ) :
    RelativeWindowOps33 (polyOps k o W) where
  space p m := relativeSourceWindow33 W p m
  lower p i j h x hx := by
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨u,hu,rfl⟩
  d_mem p m x _ := by
    change (0 : Weight.Trunc k I W (p+1+1) m)∈relativeSourceWindow33 W (p+1+1) m
    exact (relativeSourceWindow33 W (p+1+1) m).zero_mem
  b_mem p q m x y hx hy := by
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hy
    change (Weight.χ k p • DR.Vectors.op o k W (p+1) (q+1) m)
        (Weight.window k I W (p+1) m u) (Weight.window k I W (q+1) m v) ∈
      relativeSourceWindow33 W ((p+1)+(q+1)) m
    simp only [LinearMap.smul_apply,DR.Vectors.op_at,Weight.Shell.cut_b]
    apply (relativeSourceWindow33 W ((p+1)+(q+1)) m).smul_mem
    refine Submodule.mem_map.mpr ⟨Weight.Shell.B o k W (p+1) (q+1) u v,?_,rfl⟩
    change Weight.EtaFree33 (Weight.Shell.B o k W (p+1) (q+1) u v).val
    rw [Weight.Shell.B_val]
    exact Weight.etaFree_br33 o (p+1) (q+1) hu hv

variable (P : Palette k I)

def relativeTargetPosSubmodule33 (j : Side) (M p : ℤ) : Submodule k (Pos P j M p) :=
  (periodBalancedSpace33 (k:=k) (T:=P.S) (Characteristic.Unfold.factor j.parity)).comap (Pos P j M p).subtype

def relativeTargetWindow33 (j : Side) (M p : ℤ) (m : ℕ) : Submodule k (Trunc P j M p m) :=
  (relativeTargetPosSubmodule33 P j M p).map (IntervalQuotient.cut P j M p m)

variable [CharZero k]

def actualRelativeTargetWindows33 (j : Side) (M : ℤ) :
    RelativeWindowOps33 (actualSideOps31 P j M) where
  space p m := relativeTargetWindow33 P j M p m
  lower p i t h x hx := by
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨u,hu,rfl⟩
  d_mem p m x hx := by
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
    change IntervalQuotient.d P j M (p+1) m (IntervalQuotient.cut P j M (p+1) m u)∈
      relativeTargetWindow33 P j M (p+1+1) m
    rw [IntervalQuotient.cut_d]
    refine Submodule.mem_map.mpr ⟨_,?_,rfl⟩
    exact (relativeTargetTail_d33 P (j:=j) (M:=M) (r:=1) (p:=p+1) ⟨u.property,hu⟩).2
  b_mem p q m x y hx hy := by
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hy
    change (Weight.χ k p • IntervalQuotient.b P j M (p+1) (q+1) m)
        (IntervalQuotient.cut P j M (p+1) m u) (IntervalQuotient.cut P j M (q+1) m v) ∈
      relativeTargetWindow33 P j M ((p+1)+(q+1)) m
    simp only [LinearMap.smul_apply,IntervalQuotient.cut_b]
    apply (relativeTargetWindow33 P j M ((p+1)+(q+1)) m).smul_mem
    refine Submodule.mem_map.mpr ⟨IntervalQuotient.B P j M (p+1) (q+1) u v,?_,rfl⟩
    change PeriodBalanced33 (Characteristic.Unfold.factor j.parity) (IntervalQuotient.B P j M (p+1) (q+1) u v).val
    rw [IntervalQuotient.B_val]
    exact (relativeTargetTail_br33 P (j:=j) (M:=M) (r:=1) (s:=1)
      (p:=p+1) (q:=q+1) ⟨u.property,hu⟩ ⟨v.property,hv⟩).2

def relativeNativeSourceMC33 (o : Weight.Labels I) (W : ℕ) : DR.Simplicial.SetData :=
  locus (actualRelativeSourceWindows33 (k:=k) o W).ops

def relativeNativeTargetMC33 (j : Side) (M : ℤ) : DR.Simplicial.SetData :=
  locus (actualRelativeTargetWindows33 P j M).ops

#print axioms actualRelativeSourceWindows33
#print axioms actualRelativeTargetWindows33
#print axioms relativeNativeSourceMC33
#print axioms relativeNativeTargetMC33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
