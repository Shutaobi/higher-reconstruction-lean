import HigherReconstruction.DiagonalAngularFaceSingletonJoin
import Mathlib.Algebra.Polynomial.Inductions
import HigherReconstruction.HHBarCharResidual
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
namespace HigherReconstruction.ContactFormal.HKR.CF.PolynomialSource
open HigherReconstruction.CompletedDiagonalOperators HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K.HExt
open scoped Classical
variable (k I : Type) [Field k] [Fintype I] [DecidableEq I]

/-- Free graded-commutative polynomial algebra of CF A.4:
one even generator u of degree 2, and I odd generators of degree 1.
The odd variables square to zero; u is not inverted. -/
abbrev Carrier := ExteriorAlgebra (Polynomial k) (I → Polynomial k)

def coordinate : Option I → Carrier k I
  | none => algebraMap (Polynomial k) (Carrier k I) Polynomial.X
  | some i => ExteriorAlgebra.ι (Polynomial k) (Pi.single i 1)

def degree : Option I → ℤ | none => 2 | some _ => 1

omit [Fintype I] in
theorem degree_parity (i : Option I) : (degree I i) % 2 = if i = none then 0 else 1 := by
  cases i <;> simp [degree]

theorem generated : Algebra.adjoin k (Set.range (coordinate k I)) = ⊤ := by
  let S := Algebra.adjoin k (Set.range (coordinate k I))
  have gen (i : Option I) : coordinate k I i ∈ S :=
    Algebra.subset_adjoin (Set.mem_range_self i)
  have pol (p : Polynomial k) : algebraMap (Polynomial k) (Carrier k I) p ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q h g =>
      rw [map_add]
      exact S.add_mem h g
    | monomial m r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
      apply S.mul_mem
      · change algebraMap (Polynomial k) (Carrier k I) (algebraMap k (Polynomial k) r) ∈ S
        rw [← IsScalarTower.algebraMap_apply]
        exact S.algebraMap_mem r
      · exact S.pow_mem (gen none) _
  have vec (v : I → Polynomial k) : ExteriorAlgebra.ι (Polynomial k) v ∈ S := by
    rw [pi_eq_sum_univ' v,map_sum]
    apply S.sum_mem
    intro i _
    rw [map_smul,Algebra.smul_def]
    exact S.mul_mem (pol _) (gen (some i))
  apply top_unique
  intro z _
  suffices h : ∀ z : Carrier k I, z ∈ S from h z
  intro z
  induction z using CliffordAlgebra.left_induction with
  | algebraMap a => exact pol a
  | add x y h g => exact S.add_mem h g
  | ι_mul z v h => exact S.mul_mem (vec v) h

def periodic : Polynomial k →+* Periodic k :=
  (AddMonoidAlgebra.mapDomainRingHom k Int.ofNatHom).comp (Polynomial.toFinsuppIso k).toRingHom

theorem periodic_injective : Function.Injective (periodic k) :=
  (AddMonoidAlgebra.mapDomain_injective (R:=k) (f:=Int.ofNatHom) (fun _ _ h => Int.ofNat_inj.mp h)).comp (Polynomial.toFinsuppIso k).injective

theorem periodic_monomial (j : ℕ) (a : k) :
    periodic k (Polynomial.monomial j a) = AddMonoidAlgebra.single (j:ℤ) a := by
  change AddMonoidAlgebra.mapDomain Int.ofNatHom ((Polynomial.monomial j a).toFinsupp) = _
  rw [Polynomial.toFinsupp_monomial,AddMonoidAlgebra.mapDomain_single]
  rfl

def enter : Carrier k I →+* Exterior k I :=
  HigherReconstruction.Characteristic.Residual.reduce (periodic k)

open HigherReconstruction.Characteristic.K.HExt.Unary in
omit [Fintype I] in
theorem enter_theta (i : I) : enter k I (coordinate k I (some i)) = theta k i := by
  change HigherReconstruction.Characteristic.Residual.reduce (periodic k)
    (ExteriorAlgebra.ι (Polynomial k) (Pi.single i 1)) = _
  rw [HigherReconstruction.Characteristic.Residual.reduce_ι,theta]
  congr 1
  funext j
  by_cases e : j = i <;> simp [Pi.single_apply,e]

omit [Fintype I] in
theorem enter_u : enter k I (coordinate k I none) =
    algebraMap (Periodic k) (Exterior k I) (period k 1) := by
  unfold enter coordinate HigherReconstruction.Characteristic.Residual.reduce
  rw [SemilinearExterior.map_coefficient]
  congr 1
  simpa only [← Polynomial.C_mul_X_eq_monomial,Polynomial.C_1,one_mul,period] using
    periodic_monomial k 1 1

def word (l : List I) : Carrier k I :=
  (l.map fun i => coordinate k I (some i)).prod

omit [Fintype I] in
theorem enter_word (l : List I) : enter k I (word k I l) = Unary.wedge k l := by
  induction l with
  | nil => exact map_one (enter k I)
  | cons i l ih =>
    change enter k I (coordinate k I (some i) * word k I l) =
      theta k i * Unary.wedge k l
    rw [map_mul,enter_theta,ih]

def monomial (j : ℕ) (l : List I) : Carrier k I :=
  algebraMap (Polynomial k) (Carrier k I) (Polynomial.monomial j 1) * word k I l

omit [Fintype I] in
theorem enter_monomial (j : ℕ) (l : List I) :
    enter k I (monomial k I j l) = period k j • Unary.wedge k l := by
  rw [monomial,map_mul,enter_word]
  unfold enter HigherReconstruction.Characteristic.Residual.reduce
  rw [SemilinearExterior.map_coefficient,periodic_monomial,Algebra.smul_def]
  rfl

#print axioms enter_monomial
#print axioms periodic_injective
#print axioms periodic_monomial
#print axioms enter_theta
#print axioms enter_u
#print axioms degree_parity
#print axioms generated
end HigherReconstruction.ContactFormal.HKR.CF.PolynomialSource
end


