import HigherReconstruction.GZAdicArtin
import HigherReconstruction.GZAdicReflect
import HigherReconstruction.CompletedBarFiniteAdic
noncomputable section
namespace HigherReconstruction.PCDual.GZ.AdicRadical
open scoped Classical
open Finset
universe u
variable {k R A V : Type u} [Field k] [CommRing R] [Algebra k R]
    [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
    [Fintype V] (I : Ideal R)
variable [IsNoetherianRing R] [Module.Finite R A] [FiniteDimensional k (R ⧸ I)] [IsAdicComplete I A]

/-- Split basic semisimple quotient of the actual finite first jet,
with the actual indecomposable summand projections identified. -/
structure SplitFirstJet (e : V → A) where
  read : actualJet R A I 1 →ₐ[k] (V → k)
  kernel : RingHom.ker read.toRingHom = radical (actualJet R A I 1)
  marked : ∀ i, read (actualReduction k R A I 1 (e i)) = Pi.single i 1

def augmentation {e : V → A} (s : SplitFirstJet (k:=k) I e) : A →ₐ[k] (V → k) :=
  s.read.comp (actualReduction k R A I 1)

omit [Fintype V] [Algebra k R] [IsScalarTower k R A] [IsNoetherianRing R] [Module.Finite R A] [FiniteDimensional k (R ⧸ I)] in
theorem aug_radical {e : V → A} (s : SplitFirstJet (k:=k) I e) :
    RingHom.ker (augmentation I s).toRingHom = radical A := by
  have h := comap_radical (actualReduction k R A I 1).toRingHom
    (actualReduction_surj k R A I 1) (by rw [actualReduction_ker]; exact jet_inclusion I)
  rw [← h,← s.kernel]
  rfl

def splitIn (e : V → A) (total : ∑ i, e i = 1)
    (idem : ∀ i, e i * e i = e i) (orth : ∀ i j, i ≠ j → e i * e j = 0) :
    (V → k) →ₐ[k] A where
  toFun x := ∑ i, x i • e i
  map_zero' := by simp
  map_one' := by simpa using total
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_mul' x y := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,sum_eq_single i]
    · rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,idem]; rfl
    · intro j _ hij
      rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,orth i j hij.symm,smul_zero,smul_zero]
    · simp
  commutes' c := by
    change (∑ i, c • e i) = algebraMap k A c
    rw [← smul_sum, total, Algebra.smul_def, mul_one]

omit [Algebra k R] [IsScalarTower k R A] [IsNoetherianRing R] [Module.Finite R A] [FiniteDimensional k (R ⧸ I)] [IsAdicComplete I A] in
theorem marked_section {e : V → A} (s : SplitFirstJet (k:=k) I e) (total : ∑ i, e i = 1)
    (idem : ∀ i, e i * e i = e i) (orth : ∀ i j, i ≠ j → e i * e j = 0)
    (x : V → k) :
    augmentation I s (splitIn e total idem orth x) = x := by
  change augmentation I s (∑ i, x i • e i) = x
  rw [map_sum]
  funext i
  simp only [Finset.sum_apply, map_smul]
  have h (j : V) : augmentation I s (e j) = Pi.single j 1 := s.marked j
  simp [h,Pi.single_apply,Pi.smul_apply,smul_eq_mul]

#print axioms aug_radical
#print axioms marked_section
end HigherReconstruction.PCDual.GZ.AdicRadical

