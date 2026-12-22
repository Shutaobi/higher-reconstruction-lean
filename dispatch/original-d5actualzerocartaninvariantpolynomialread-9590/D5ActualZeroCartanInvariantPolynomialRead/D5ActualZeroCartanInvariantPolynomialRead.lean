import D5GeoActualCartanCentralPolynomial
import D5ActualCentralMcKayD5InvariantOrigin
import D5GeoActualCartanFibreRationalPoint

/-! Literal polynomial invariant substitution on the normalized
zero-Cartan fibre of the original Wire. Its axes are (X,Y,Z)
in the same order as the actual polynomial family and the
original formal McKay read, but no formal power series limits occur. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina

open HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
universe u
variable (K : Type u) [Field K]

def actualZeroCartanInvariantPolyVar (i : K) (j : Fin 3) : MvPolynomial Bool K :=
  let a : MvPolynomial Bool K := MvPolynomial.X false
  let b : MvPolynomial Bool K := MvPolynomial.X true
  let h : MvPolynomial Bool K := MvPolynomial.C (1 / 2 : K)
  if j = 0 then invariantX a b h
  else if j = 1 then invariantZ a b
  else invariantY a b (MvPolynomial.C i) h

def actualZeroCartanInvariantPolynomialAmbient (i : K) : Raw K →+* MvPolynomial Bool K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (actualZeroCartanInvariantPolyVar K i)

theorem actualZeroCartanInvariantPolynomialAmbient_X (i : K) (j : Fin 3) :
    actualZeroCartanInvariantPolynomialAmbient K i (MvPolynomial.X j) =
      actualZeroCartanInvariantPolyVar K i j :=
  MvPolynomial.eval₂Hom_X' _ _ _

variable [CharZero K]

theorem actualZeroCartanInvariantPolynomialAmbient_relation (i : K) (hi : i ^ 2 = -1) :
    actualZeroCartanInvariantPolynomialAmbient K i (ActualCartanFibrePolynomial (0 : Vec K)) = 0 := by
  let a : MvPolynomial Bool K := MvPolynomial.X false
  let b : MvPolynomial Bool K := MvPolynomial.X true
  let j : MvPolynomial Bool K := MvPolynomial.C i
  let h : MvPolynomial Bool K := MvPolynomial.C (1 / 2 : K)
  have hj : j ^ 2 = -1 := by
    change ((MvPolynomial.C i : MvPolynomial Bool K) ^ 2) = -1
    rw [← map_pow, hi, map_neg, map_one]
  have hhalf : (2 : K) * (1 / 2) = 1 := by norm_num
  have hn : (2 : MvPolynomial Bool K) * h = 1 := by
    have h' := congrArg (fun x : K => (MvPolynomial.C x : MvPolynomial Bool K)) hhalf
    simpa only [map_mul, map_ofNat, map_one] using h'
  rw [actualD5Central_polynomial K]
  change actualZeroCartanInvariantPolynomialAmbient K i
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 1 ^ 4) = 0
  simp only [map_add, map_mul, map_pow, actualZeroCartanInvariantPolynomialAmbient_X]
  change invariantX a b h ^ 2 + invariantZ a b * invariantY a b j h ^ 2 + invariantZ a b ^ 4 = 0
  rw [mul_comm (invariantZ a b) (invariantY a b j h ^ 2)]
  exact invariantCoordinates_read_H₀ a b j h hj hn

def actualZeroCartanInvariantPolynomialRead (i : K) (hi : i ^ 2 = -1) :
    ActualCartanFibreRing (0 : Vec K) →+* MvPolynomial Bool K := by
  refine Ideal.Quotient.lift _ (actualZeroCartanInvariantPolynomialAmbient K i) ?_
  have h : ActualCartanFibreIdeal (0 : Vec K) ≤ RingHom.ker (actualZeroCartanInvariantPolynomialAmbient K i) := by
    refine Ideal.span_le.mpr ?_
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact RingHom.mem_ker.mpr (actualZeroCartanInvariantPolynomialAmbient_relation K i hi)
  exact fun _ hp => RingHom.mem_ker.mp (h hp)

theorem actualZeroCartanInvariantPolynomialRead_X (i : K) (hi : i ^ 2 = -1) (j : Fin 3) :
    actualZeroCartanInvariantPolynomialRead K i hi
      (Ideal.Quotient.mk (ActualCartanFibreIdeal (0 : Vec K)) (MvPolynomial.X j)) =
    actualZeroCartanInvariantPolyVar K i j :=
  actualZeroCartanInvariantPolynomialAmbient_X K i j

#print axioms actualZeroCartanInvariantPolynomialAmbient_relation
#print axioms actualZeroCartanInvariantPolynomialRead
#print axioms actualZeroCartanInvariantPolynomialRead_X

end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
end
