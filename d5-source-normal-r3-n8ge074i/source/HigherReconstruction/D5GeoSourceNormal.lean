import HigherReconstruction.D5GeoFlatNormalKernel
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
Finite homogeneous reduction in the literal D5 quotient. The square
relation removes two X factors without changing weight. The resulting
finite normal coefficients feed the accepted triangular kernel theorem.
No invariant-ring surjectivity or formal completion is used.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SourceNormal

open Chart (Axis Ring3)
open PolynomialKernel (NormalIndex flat_normal_kernel)
open CovariantChart (onCentral)
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

abbrev R₀ (K : Type u) [Field K] := Fibre.RingOf (Surface.surf : Ring3 K)
private abbrev q (K : Type u) [Field K] : Ring3 K →ₐ[K] R₀ K :=
  Ideal.Quotient.mkₐ K (Ideal.span {(Surface.surf : Ring3 K)})

private def polyPower : MvPolynomial Axis K →ₐ[K] Ring3 K :=
  { MvPolynomial.coeToMvPowerSeries.ringHom with
    commutes' := fun a => by
      change ((MvPolynomial.C a : MvPolynomial Axis K) : Ring3 K) = _
      rw [MvPolynomial.coe_C,MvPowerSeries.c_eq_algebraMap] }

def readPoly : MvPolynomial Axis K →ₐ[K] R₀ K := (q K).comp polyPower

private theorem read_X (i : Axis) :
    readPoly (MvPolynomial.X i : MvPolynomial Axis K) = q K (MvPowerSeries.X i) :=
  congrArg (q K) (MvPolynomial.coe_X i)

local notation "qx" => q K (MvPowerSeries.X Axis.x)
local notation "qy" => q K (MvPowerSeries.X Axis.u)
local notation "qz" => q K (MvPowerSeries.X Axis.z)

private def value (a b c : ℕ) : R₀ K := qx^a * qy^b * qz^c
private def rawWeight (a b c : ℕ) : ℕ := 8*a + 4*b + 6*c
def sourceWeight (v : Axis →₀ ℕ) : ℕ := rawWeight (v Axis.x) (v Axis.u) (v Axis.z)

private def readNormal (t : NormalIndex) : R₀ K := readPoly (PolynomialKernel.normal t)
private def normalSpan (d : ℕ) : Submodule K (R₀ K) :=
  Submodule.span K ((readNormal (K:=K)) '' {t | PolynomialKernel.weight t=d})

private theorem readNormal_value (t : NormalIndex) :
    readNormal (K:=K) t = value t.1.toNat t.2.1 t.2.2 := by
  simp only [readNormal,PolynomialKernel.normal,map_mul,map_pow,read_X,value]

private theorem generator_mem (t : NormalIndex) :
    readNormal (K:=K) t ∈ normalSpan (K:=K) (PolynomialKernel.weight t) :=
  Submodule.subset_span ⟨t,rfl,rfl⟩

private theorem reduce_square : (qx : R₀ K)^2 = -(qy*qz^2) - qy^4 := by
  have h0 : q K (Surface.surf : Ring3 K) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {(Surface.surf : Ring3 K)}) Surface.surf = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h : (qx : R₀ K)^2 + qy*qz^2 + qy^4 = 0 := by
    simpa only [Surface.surf,map_add,map_mul,map_pow] using h0
  linear_combination h

private theorem shift_two (a b c : ℕ) :
    value (K:=K) (a+2) b c = -value a (b+1) (c+2) - value a (b+4) c := by
  unfold value
  rw [pow_add (qx : R₀ K) a 2,reduce_square,pow_succ (qy : R₀ K) b,
    pow_add (qz : R₀ K) c 2,pow_add (qy : R₀ K) b 4]
  ring

private theorem value_mem (a : ℕ) :
    ∀ b c, value (K:=K) a b c ∈ normalSpan (K:=K) (rawWeight a b c) := by
  induction a using Nat.twoStepInduction with
  | zero =>
    intro b c
    have h := generator_mem (K:=K) (false,b,c)
    rw [readNormal_value] at h
    exact h
  | one =>
    intro b c
    have h := generator_mem (K:=K) (true,b,c)
    rw [readNormal_value] at h
    exact h
  | more a ih _ =>
    intro b c
    have hg₁ : rawWeight a (b+1) (c+2) = rawWeight (a+2) b c := by
      unfold rawWeight
      omega
    have hg₂ : rawWeight a (b+4) c = rawWeight (a+2) b c := by
      unfold rawWeight
      omega
    have h₁ := ih (b+1) (c+2)
    have h₂ := ih (b+4) c
    rw [hg₁] at h₁
    rw [hg₂] at h₂
    rw [shift_two]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ h₁) h₂

private theorem monomial_axes (v : Axis →₀ ℕ) (k : K) :
    MvPolynomial.monomial v k =
      MvPolynomial.C k * (MvPolynomial.X Axis.x)^v Axis.x *
        (MvPolynomial.X Axis.u)^v Axis.u * (MvPolynomial.X Axis.z)^v Axis.z := by
  have hv : v = Finsupp.single Axis.x (v Axis.x) + Finsupp.single Axis.u (v Axis.u) +
      Finsupp.single Axis.z (v Axis.z) := by
    ext j
    cases j <;> simp
  calc
    MvPolynomial.monomial v k =
      MvPolynomial.monomial (Finsupp.single Axis.x (v Axis.x) +
        Finsupp.single Axis.u (v Axis.u) + Finsupp.single Axis.z (v Axis.z)) k :=
      congrArg (fun e => MvPolynomial.monomial e k) hv
    _ = _ := by
      rw [MvPolynomial.monomial_add_single,MvPolynomial.monomial_add_single,
        ←MvPolynomial.C_mul_X_pow_eq_monomial]

private theorem read_monomial (v : Axis →₀ ℕ) (k : K) :
    readPoly (MvPolynomial.monomial v k) = k • value (v Axis.x) (v Axis.u) (v Axis.z) := by
  simp only [monomial_axes,map_mul,map_pow,read_X,MvPolynomial.algHom_C,Algebra.smul_def,value,
    mul_assoc]

private theorem poly_mem (f : MvPolynomial Axis K) (d : ℕ)
    (grade : ∀ v ∈ f.support, sourceWeight v=d) : readPoly f ∈ normalSpan (K:=K) d := by
  classical
  have eq : readPoly f = ∑ v ∈ f.support, readPoly (MvPolynomial.monomial v (f.coeff v)) :=
    (congrArg (readPoly (K:=K)) (MvPolynomial.as_sum f)).trans (map_sum _ _ _)
  rw [eq]
  apply Submodule.sum_mem
  intro v hv
  rw [read_monomial,←grade v hv]
  exact Submodule.smul_mem _ _ (value_mem (K:=K) _ _ _)

/-- Every finite homogeneous source polynomial has an actual normal
representative of the same weight in the original completed quotient. -/
theorem homogeneous_reduce (f : MvPolynomial Axis K) (d : ℕ)
    (grade : ∀ v ∈ f.support, sourceWeight v=d) :
    ∃ a : NormalIndex →₀ K, (∀ t ∈ a.support, PolynomialKernel.weight t=d) ∧
      readPoly (∑ t ∈ a.support, MvPolynomial.C (a t) * PolynomialKernel.normal t) = readPoly f := by
  have hs := poly_mem f d grade
  change readPoly f ∈ Submodule.span K ((readNormal (K:=K)) '' {t | PolynomialKernel.weight t=d}) at hs
  obtain ⟨a,ha,e⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hs
  have hsupp : ∀ t ∈ a.support, PolynomialKernel.weight t=d := fun t ht => (Finsupp.mem_supported K a).mp ha ht
  refine ⟨a,hsupp,?_⟩
  rw [←e,Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  change readPoly (MvPolynomial.C (a t) * PolynomialKernel.normal t) = a t • readNormal t
  rw [map_mul,MvPolynomial.algHom_C,Algebra.smul_def,readNormal]

variable [CharZero K]

/-- The exact quotient-to-cover map is injective on image classes of
finite homogeneous polynomials, not yet on arbitrary completed series. -/
theorem homogeneous_source_kernel (ι : K) (hi : ι^2 = -1) (f : MvPolynomial Axis K) (d : ℕ)
    (grade : ∀ v ∈ f.support, sourceWeight v=d)
    (zeroCover : onCentral ι hi (readPoly f) = 0) : readPoly f = 0 := by
  obtain ⟨a,ha,e⟩ := homogeneous_reduce f d grade
  have hz : onCentral ι hi (readPoly (∑ t ∈ a.support, MvPolynomial.C (a t) * PolynomialKernel.normal t)) = 0 := by
    rw [e,zeroCover]
  have van := flat_normal_kernel ι hi a.support d a ha hz
  have word : (∑ t ∈ a.support, MvPolynomial.C (a t) * PolynomialKernel.normal t : MvPolynomial Axis K) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [van t ht, map_zero, zero_mul]
  rw [←e,word,map_zero]

#print axioms homogeneous_reduce
#print axioms homogeneous_source_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SourceNormal
end
