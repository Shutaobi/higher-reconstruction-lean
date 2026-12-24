import HigherReconstruction.PaperJoins.Sec033ActualFoldedFlatPeriodScalarChange
import HigherReconstruction.PeifferCountTaylor

/-! Coefficient embeddings preserve the full *parity* suspended bar
identities of genuine fixed-period folded dg algebras. No ungraded U
minimal-model uniqueness, strict U-comparison, or right-equivalence
conclusion is taken as an input. In the odd-odd product and odd
differential the actual u inverse remains in the earlier checked
folded flat operations. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] {I : Type w} [Fintype I]
variable {A : Type z}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

/-- Honest parity representative for an unshifted output degree. -/
def foldedRowParity33 (g : A→ℤ) (w : List A) : Bool :=
  decide ((degree g w+1)%2=1)

def foldedRowDegree33 (g : A→ℤ) (w : List A) : ℤ :=
  foldDegree33 (foldedRowParity33 g w)

def foldedQuadratic33 (g : A→ℤ) (F : Rows k I A) (w : List A) : Square.Flat k I :=
  ((splits w).map fun q =>
    koszulSign k (degree g q.1) •
      foldedFlatProduct33 (foldedRowParity33 g q.1) (foldedRowParity33 g q.2)
        (F q.1) (F q.2)).sum

/-- Actual strict units of a parity-suspended field minimal algebra;
the support degree is modulo two. -/
structure FoldedMinimalRows33 (g : A→ℤ) (u : A) (m : Ops k A) : Prop where
  unitDegree : g u = -1
  empty : m []=0
  unary : ∀ i,m [i]=0
  grade : ∀ w i,i ∈ (m w).support → (g i)%2 = (degree g w+1)%2
  square : ∀ w,insertionBar g m (insertionBar g m (word w))=0
  unitLeft : ∀ i,m [u,i]=-Finsupp.single i 1
  unitRight : ∀ i,m [i,u]=koszulSign k (g i) • Finsupp.single i 1
  higher : ∀ w,u∈w → 3≤w.length → m w=0

structure FoldedTaylorRows33 (b : I→P k I) (e : Bool) (g : A→ℤ) (u : A)
    (m : Ops k A) (F : Rows k I A) : Prop where
  empty : F []=0
  grade : ∀ w,Homogeneous e (foldedRowDegree33 g w) (F w)
  chain : ∀ w,weigh F (insertionBar g m (word w)) =
    foldedFlatDiff33 b (foldedRowParity33 g w) (F w) + foldedQuadratic33 g F w
  unit : F [u]=(1,0)
  higher : ∀ w,u∈w → 2≤w.length → F w=0

variable (ι : k→+* K)

theorem foldedQuadratic_change33 (g : A→ℤ) (F : Rows k I A) (w : List A) :
    flat ι I (foldedQuadratic33 g F w)=foldedQuadratic33 g (changeRows ι F) w := by
  simp only [foldedQuadratic33,map_list_sum,List.map_map,Function.comp_def,flat_smul,
    sign_change,foldedFlatProduct_change33,changeRows]

theorem foldedChain_change33 (b : I→P k I) (g : A→ℤ) (m : Ops k A)
    (F : Rows k I A) (w : List A) :
    weigh (changeRows ι F) (insertionBar g (ops ι m) (word w)) =
      foldedFlatDiff33 (columns ι b) (foldedRowParity33 g w) (changeRows ι F w) +
        foldedQuadratic33 g (changeRows ι F) w ↔
    weigh F (insertionBar g m (word w)) =
      foldedFlatDiff33 b (foldedRowParity33 g w) (F w) + foldedQuadratic33 g F w := by
  refine Iff.trans ?_ (flat_inj ι (I:=I)).eq_iff
  rw [weigh_change,insert_word,map_add,foldedFlatDiff_change33,foldedQuadratic_change33]
  rfl

theorem foldedTaylor_iff33 {b : I→P k I} {e : Bool} {g : A→ℤ} {u : A}
    {m : Ops k A} {F : Rows k I A} :
    FoldedTaylorRows33 (columns ι b) e g u (ops ι m) (changeRows ι F) ↔
      FoldedTaylorRows33 b e g u m F := by
  constructor
  · intro h
    refine ⟨flat_inj ι (h.empty.trans (map_zero _).symm),
      fun w=>(grade_iff ι _ _ _).mp (h.grade w),
      fun w=>(foldedChain_change33 ι _ _ _ _ w).mp (h.chain w),?_,?_⟩
    · exact flat_inj ι (h.unit.trans (flat_unit ι).symm)
    · intro w hu hw
      exact flat_inj ι ((h.higher w hu hw).trans (map_zero _).symm)
  · intro h
    refine ⟨by rw [changeRows,h.empty,map_zero],
      fun w=>(grade_iff ι _ _ _).mpr (h.grade w),
      fun w=>(foldedChain_change33 ι _ _ _ _ w).mpr (h.chain w),?_,?_⟩
    · rw [changeRows,h.unit,flat_unit]
    · intro w hu hw
      rw [changeRows,h.higher w hu hw,map_zero]

omit [Fintype I] in
theorem foldedMinimal_iff33 (g : A→ℤ) (u : A) (m : Ops k A) :
    FoldedMinimalRows33 g u (ops ι m) ↔ FoldedMinimalRows33 g u m := by
  have hz (w : List A) : ops ι m w=0 ↔ m w=0 := by
    unfold ops
    exact ⟨fun h=>row_inj ι (h.trans (map_zero _).symm),fun h=>by rw [h,map_zero]⟩
  have hl (i : A) : ops ι m [u,i] = -(Finsupp.single i 1) ↔
      m [u,i] = -(Finsupp.single i 1) := by
    refine Iff.trans ?_ (row_inj ι).eq_iff
    simp only [ops,map_neg,row_single,map_one]
  have hr (i : A) : ops ι m [i,u]=koszulSign K (g i) • Finsupp.single i 1 ↔
      m [i,u]=koszulSign k (g i) • Finsupp.single i 1 := by
    refine Iff.trans ?_ (row_inj ι).eq_iff
    simp only [ops,Finsupp.smul_single,smul_eq_mul,mul_one,row_single,sign_change]
  constructor
  · intro h
    refine ⟨h.unitDegree,(hz _).mp h.empty,fun i=>(hz _).mp (h.unary i),
      fun w i hi=>h.grade w i (by rw [ops,row_support];exact hi),?_,
      fun i=>(hl i).mp (h.unitLeft i),fun i=>(hr i).mp (h.unitRight i),
      fun w hu hw=>(hz _).mp (h.higher w hu hw)⟩
    intro w
    exact word_inj ι (by rw [double,h.square,map_zero])
  · intro h
    refine ⟨h.unitDegree,(hz _).mpr h.empty,fun i=>(hz _).mpr (h.unary i),?_,?_,
      fun i=>(hl i).mpr (h.unitLeft i),fun i=>(hr i).mpr (h.unitRight i),
      fun w hu hw=>(hz _).mpr (h.higher w hu hw)⟩
    · intro w i hi
      rw [ops,row_support] at hi
      exact h.grade w i hi
    · intro w
      rw [←double,h.square,map_zero]

#print axioms foldedQuadratic_change33
#print axioms foldedChain_change33
#print axioms foldedTaylor_iff33
#print axioms foldedMinimal_iff33
end HigherReconstruction.ContactDescent.Small
