import HigherReconstruction.DiagonalDGARestrict
import HigherReconstruction.DiagonalClassProduct

/-!
# Cohomology commutes with restriction of the coefficient ring

The kernels and images agree on underlying sets. The restricted map
on classes is genuinely k-linear, not merely additive.
-/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
open DiagonalClasses

variable (φ : k →+* R) {D E : Cochain.{v,w} R} {n : ℤ}

theorem boundary_iff (x : D.X n) :
    x ∈ boundaries D n ↔ x ∈ boundaries (DiagonalTensor.forget φ D) n := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  rw [boundary_at,boundary_at]
  rfl

def reduceCycle (x : cycles D n) : cycles (DiagonalTensor.forget φ D) n := ⟨x.val,x.property⟩

def reduce (D : Cochain.{v,w} R) (n : ℤ) (x : H D n) : H (DiagonalTensor.forget φ D) n :=
  cls (DiagonalTensor.forget φ D) n (reduceCycle φ (pick D n x))

theorem reduce_cls (x : cycles D n) :
    reduce φ D n (cls D n x) = cls (DiagonalTensor.forget φ D) n (reduceCycle φ x) := by
  apply (cls_eq _ _).mpr
  exact (boundary_iff φ (D := D) (n := n) _).mp ((cls_eq _ _).mp (cls_pick _))

def reduceH (D : Cochain.{v,w} R) (n : ℤ) :
    H D n ≃+ H (DiagonalTensor.forget φ D) n where
  toFun := reduce φ D n
  invFun x := cls D n ⟨(pick _ _ x).val,(pick _ _ x).property⟩
  left_inv x := by
    refine Eq.trans ?_ (cls_pick x)
    apply (cls_eq _ _).mpr
    exact (boundary_iff φ (D := D) (n := n) _).mpr ((cls_eq _ _).mp (cls_pick (reduce φ D n x)))
  right_inv x := by
    rw [reduce_cls]
    exact cls_pick x
  map_add' x y := by
    obtain ⟨x,rfl⟩ := (exacts D n).mkQ_surjective x
    obtain ⟨y,rfl⟩ := (exacts D n).mkQ_surjective y
    change reduce φ D n (cls D n x + cls D n y) = reduce φ D n (cls D n x) + reduce φ D n (cls D n y)
    rw [← map_add,reduce_cls,reduce_cls,reduce_cls,← map_add]
    rfl

theorem reduceH_cls (x : cycles D n) :
    reduceH φ D n (cls D n x) = cls (DiagonalTensor.forget φ D) n (reduceCycle φ x) := reduce_cls _ _

theorem reduceH_smul (c : k) (x : H D n) : reduceH φ D n (φ c • x) = c • reduceH φ D n x := by
  obtain ⟨x,rfl⟩ := (exacts D n).mkQ_surjective x
  change reduceH φ D n (φ c • cls D n x) = c • reduceH φ D n (cls D n x)
  rw [← map_smul,reduceH_cls,reduceH_cls,← map_smul]
  rfl

#print axioms reduceH
#print axioms reduceH_cls
#print axioms reduceH_smul
end
end HigherReconstruction.DiagonalDGA
