import HigherReconstruction.D5GeoRescaled

/-!
# Ordered coordinates on completed paths

Use the normal order tⁿ followed by an arrow word. Right multiplication
by an arrow preserves this order. On the scalar part at each vertex,
strip a single t. The slicing maps are additive and K-linear.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

namespace Ordered

abbrev L (K : Type*) [Field K] : ℕ → Ideal (P K) := Moment.level (R:=Base K) (ideal K)
def τ (K : Type*) [Field K] : P K := algebraMap (Base K) (P K) t
def shiftDown (f : Base K) : Base K := PowerSeries.mk (fun n => PowerSeries.coeff (n+1) f)

def bundle (f : V → Base K) : P K := ∑ i, f i • e i
def scalarPart (p : P K) : P K := bundle fun i => coeff (R:=Base K) i [] p
def smaller (p : P K) : P K := bundle fun i => shiftDown (coeff (R:=Base K) i [] p)
def head (p : P K) : P K := liftPoints (point p)

theorem left_τ (p : P K) : τ K * p = (t : Base K) • p := (Algebra.smul_def (t : Base K) p).symm

theorem right_τ (p : P K) : p * τ K = (t : Base K) • p := by
  rw [← left_τ,τ,Algebra.commutes]

theorem coeff_bundle (f : V → Base K) (v : V) (w : List Edge) :
    coeff (R:=Base K) v w (bundle f) = if w=[] then f v else 0 := by
  simp [bundle,coeff_e,mul_ite,ite_and]

theorem down_up (f : Base K) : shiftDown (t*f) = f := by
  apply PowerSeries.ext
  intro n
  rw [shiftDown,PowerSeries.coeff_mk,t,PowerSeries.coeff_succ_X_mul]

theorem up_down (f : Base K) :
    PowerSeries.C (PowerSeries.constantCoeff f) + t * shiftDown f = f := by
  apply PowerSeries.ext
  intro n
  rw [map_add,t]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_C,if_neg (Nat.succ_ne_zero _),PowerSeries.coeff_succ_X_mul,
      shiftDown,PowerSeries.coeff_mk,zero_add]

theorem down_add (f g : Base K) : shiftDown (f+g) = shiftDown f + shiftDown g := by
  ext n; simp [shiftDown]

theorem down_const (f : Base K) (k : K) :
    shiftDown (PowerSeries.C k * f) = PowerSeries.C k * shiftDown f := by
  ext n; simp [shiftDown,PowerSeries.coeff_C_mul]

theorem scalar_split (p : P K) :
    scalarPart p = head p + τ K * smaller p := by
  apply ext
  intro v w
  rw [scalarPart,coeff_bundle,map_add,head,coeff_points,left_τ,map_smul,
      smaller,coeff_bundle,smul_eq_mul]
  split
  · exact (up_down _).symm
  · simp

theorem bundle_add (f g : V → Base K) : bundle (f+g) = bundle f + bundle g := by
  simp [bundle,add_smul,Finset.sum_add_distrib]

theorem smaller_add (p q : P K) : smaller (p+q) = smaller p + smaller q := by
  simp [smaller,bundle,down_add,add_smul,Finset.sum_add_distrib]

theorem head_add (p q : P K) : head (p+q) = head p + head q := by
  simp [head,liftPoints,point,coef₀,add_smul,Finset.sum_add_distrib]

theorem smaller_smul (p : P K) (k : K) :
    smaller (PowerSeries.C k • p) = PowerSeries.C k • smaller p := by
  simp [smaller,bundle,down_const,Finset.smul_sum,smul_smul]

theorem head_smul (p : P K) (k : K) :
    head (PowerSeries.C k • p) = PowerSeries.C k • head p := by
  simp [head,liftPoints,point,coef₀,Finset.smul_sum,smul_smul]


end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
