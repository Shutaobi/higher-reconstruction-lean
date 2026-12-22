import HigherReconstruction.DiagonalScalarMatrix

/-!
# The uncompleted Eisenbud stabilization and its ordinary dg endomorphism algebra
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower

abbrev rows (k I : Type*) [Field k] (n : ℤ) [Fintype I] :=
  DiagonalWeights.piece (exteriorPiBasis (Target k I) I) (len I) n

scoped instance rowsModule (n : ℤ) :
    Module (Coeff k I) (rows k I n) := Module.compHom _ baseSpec

variable (b : I → P k I)
def D : ordinary k I :=
  factorization (rowAll (fun i => AddMonoidAlgebra.single 0 (X i)))
    (fun i => AddMonoidAlgebra.single 1 (b i))

theorem D_degree : wt 1 (D b) :=
  factorization_pi _ _ (rowAll_const (fun i => X i)) (fun i => Mono.single _ _ (by decide))

theorem D_odd : parity (D b) = - D b := factorization_odd _ _

theorem D_square {F : P k I} (hb : Splits F b) :
    D b * D b = scalar (AddMonoidAlgebra.single 1 F) := by
  rw [D,factorization_square,rowAll_apply,← hb]
  simp only [AddMonoidAlgebra.single_mul_single,zero_add]
  congr 1
  exact (map_sum (AddMonoidAlgebra.singleAddHom (1 : ℤ) : P k I →+ Target k I)
    (fun i => X i * b i) Finset.univ).symm

theorem delta_wt {n : ℤ} {x : ordinary k I} (hx : wt n x) :
    wt (n+1) (delta (D b) x) := by
  rw [delta_apply,parity_twist n x hx]
  have hm := (D_degree b).mul hx
  rw [add_comm 1 n] at hm
  apply hm.sub
  apply degree.mul _ (D_degree b)
  unfold twist
  split
  · exact hx
  · exact hx.neg

def d (n : ℤ) : rows k I n →ₗ[Coeff k I] rows k I (n+1) where
  toFun x := ⟨delta (D b) x.val,delta_wt b x.property⟩
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' a x := Subtype.ext (map_smul ((delta (D b)).restrictScalars (P k I)) (baseSpec a) x.val)

def B : Cochain.{max u v, max u v} (Coeff k I) where
  X := fun n => rows k I n
  d := d b
  dd _ x := Subtype.ext (delta_sq _ _ x.val)

theorem d_apply (n : ℤ) (x : (B b).X n) :
    ((B b).d n x).val = D b * x.val - twist n x.val * D b := by
  change delta (D b) x.val = _
  rw [delta_apply,parity_twist n x.val x.property]

#print axioms D_degree
#print axioms D_square
#print axioms B
#print axioms d_apply
end
end HigherReconstruction.DiagonalOrdinary
