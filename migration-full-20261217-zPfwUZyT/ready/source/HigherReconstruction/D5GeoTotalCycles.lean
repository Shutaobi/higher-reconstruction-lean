import HigherReconstruction.HHPeriodProduct
import HigherReconstruction.HHBarGradedTotal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
The total cohomology algebra as the actual quotient of closed elements
by exact elements. A general primitive need not be homogeneous: the
projection argument below uses the full grading of the dg algebra.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide
  HigherReconstruction.Periodic HigherReconstruction.BarCoderivation
universe u
variable {K : Type u} [Field K] {A L L' : AlgebraDG K}

theorem d_mul_closed (x : L.T) {y : L.T} (hy : L.d y = 0) :
    L.d (x*y) = L.d x * y := by
  letI := L.valid.grading.chooseDecomposition
  let F := LinearMap.mulRight K y
  apply sub_eq_zero.mp
  change x ∈ LinearMap.ker ((L.d.comp F) - (F.comp L.d))
  apply At.of_parts L.W
  intro i
  change L.d (At.part L.W i x*y) - L.d (At.part L.W i x)*y = 0
  rw [L.valid.leibniz (At.part_mem _ _ _),hy,mul_zero,smul_zero,add_zero,sub_self]

theorem closed_mul_exact {x : L.T} (hx : L.d x = 0) (y : L.T) :
    x*L.d y ∈ LinearMap.range L.d := by
  letI := L.valid.grading.chooseDecomposition
  change x ∈ (LinearMap.range L.d).comap (LinearMap.mulRight K (L.d y))
  apply At.of_parts L.W
  intro i
  have he := At.part_closed L.W L.d (fun _ _ hi => L.valid.shift hi) i x hx
  refine ⟨koszulSign K i • (At.part L.W i x*y),?_⟩
  have s : koszulSign K i * koszulSign K i = 1 := by unfold koszulSign; split <;> simp
  change L.d _ = At.part L.W i x * L.d y
  rw [map_smul,L.valid.leibniz (At.part_mem _ _ _),he,zero_mul,zero_add,smul_smul,s,one_smul]

def cycles (L : AlgebraDG K) : Subalgebra K L.T where
  carrier := {x | L.d x = 0}
  zero_mem' := map_zero _
  add_mem' := by
    intro x y hx hy
    exact (map_add L.d x y).trans ((congrArg₂ (· + ·) hx hy).trans (zero_add _))
  one_mem' := L.d_one
  mul_mem' := by
    intro x y hx hy
    exact (d_mul_closed (L:=L) x hy).trans ((congrArg (· * y) hx).trans (zero_mul _))
  algebraMap_mem' := by
    intro c
    change L.d (algebraMap K L.T c) = 0
    rw [Algebra.algebraMap_eq_smul_one,map_smul,L.d_one,smul_zero]

def boundaries (L : AlgebraDG K) : Ideal (cycles L) where
  carrier := {x | x.val ∈ LinearMap.range L.d}
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,(map_add L.d a b).trans (congrArg₂ (· + ·) ha hb)⟩
  smul_mem' := by
    rintro r x ⟨a,ha⟩
    change r.val*x.val ∈ LinearMap.range L.d
    rw [← ha]
    exact closed_mul_exact r.property a

instance two (L : AlgebraDG K) : (boundaries L).IsTwoSided where
  mul_mem_of_left := by
    rintro x y ⟨a,ha⟩
    exact ⟨a*y.val,(d_mul_closed (L:=L) a y.property).trans (congrArg (· * y.val) ha)⟩

abbrev Total (L : AlgebraDG K) := cycles L ⧸ boundaries L

def classOf (L : AlgebraDG K) : cycles L →ₐ[K] Total L :=
  Ideal.Quotient.mkₐ _ _

theorem class_surj (L : AlgebraDG K) : Function.Surjective (classOf L) :=
  Ideal.Quotient.mkₐ_surjective _ _

theorem vanishes {x : cycles L} :
    classOf L x = 0 ↔ ∃ b, L.d b = x.val := Ideal.Quotient.eq_zero_iff_mem

theorem class_eq {x y : cycles L} :
    classOf L x = classOf L y ↔ ∃ b, L.d b = x.val - y.val := by
  rw [← sub_eq_zero,← map_sub,vanishes]
  rfl

end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
