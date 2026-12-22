import HigherReconstruction.HHBarGrading

/-!
# Actual graded cohomology of the underlying dg algebra

The last step in the semi-free proof uses the represented cohomology
of the free rank-one object. Here we pin its intended graded modules
to the literal cycles and boundaries inside Λ, with the left H⁰-action
given by multiplication, rather than positing an unrelated family.
-/
namespace HigherReconstruction.HHSemi
open HHBarMap BarCoderivation BarDesuspension
noncomputable section
universe u
variable {k A R Λ : Type u} [Field k] [Ring R] [Algebra k R] [Ring Λ] [Algebra k Λ]
  {N : Model k A R} (P : DGSide N Λ)


def cycles (i : ℤ) : Submodule k Λ := P.weight i ⊓ LinearMap.ker P.dQ

def boundary (i : ℤ) : P.weight (i-1) →ₗ[k] cycles P i where
  toFun x := ⟨P.dQ x.val, by
    constructor
    · simpa only [sub_add_cancel] using P.dQ_grade x.property
    · exact P.dQ_sq x.val⟩
  map_add' x y := Subtype.ext (map_add P.dQ _ _)
  map_smul' c x := Subtype.ext (map_smul P.dQ c _)

abbrev Cohom (i : ℤ) := cycles P i ⧸ LinearMap.range (boundary P i)

def cls (i : ℤ) : cycles P i →ₗ[k] Cohom P i := (LinearMap.range (boundary P i)).mkQ

theorem cls_zero {i : ℤ} (x : cycles P i) :
    cls P i x = 0 ↔ ∃ y ∈ P.weight (i-1), P.dQ y = x.val := by
  rw [cls,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y.val,y.property,congrArg Subtype.val h⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨⟨y,hy⟩,Subtype.ext h⟩

theorem cls_surjective (i : ℤ) : Function.Surjective (cls P i) :=
  Submodule.mkQ_surjective _

theorem cohom_nonpositive {i : ℤ} (hi : 0 < i) : Subsingleton (Cohom P i) := by
  have kill (z : cycles P i) : z = 0 := by
    apply Subtype.ext
    have hz : z.val ∈ P.weight i := z.property.1
    rw [P.nonpositive hi] at hz
    exact hz
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := cls_surjective P i x
  obtain ⟨b,rfl⟩ := cls_surjective P i y
  rw [kill a,kill b]

theorem dQ_zero {x : Λ} (hx : x ∈ P.weight 0) : P.dQ x = 0 := by
  have h := P.dQ_grade hx
  rw [P.nonpositive (by decide : (0:ℤ) < 0 + 1)] at h
  exact h

theorem left_dQ {x : Λ} (hx : x ∈ P.weight 0) (y : Λ) :
    P.dQ (x*y) = x * P.dQ y := by
  rw [P.dQ_leibniz hx, dQ_zero P hx, sign_zero, one_smul, zero_mul, zero_add]

theorem mul_weight_zero {x y : Λ} {i : ℤ} (hx : x ∈ P.weight 0) (hy : y ∈ P.weight i) :
    x*y ∈ P.weight i := by simpa only [zero_add] using P.mul_grade hx hy

def leftCycle (i : ℤ) (u : P.weight 0) : cycles P i →ₗ[k] cycles P i where
  toFun z := ⟨u.val * z.val, by
    constructor
    · exact mul_weight_zero P u.property z.property.1
    · change P.dQ _ = 0
      rw [left_dQ P u.property, LinearMap.mem_ker.mp z.property.2, mul_zero]⟩
  map_add' z z' := Subtype.ext (mul_add _ _ _)
  map_smul' c z := Subtype.ext (mul_smul_comm _ _ _)

def leftCohom (i : ℤ) (u : P.weight 0) : Cohom P i →ₗ[k] Cohom P i :=
  (LinearMap.range (boundary P i)).mapQ (LinearMap.range (boundary P i)) (leftCycle P i u) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨u.val*x.val,mul_weight_zero P u.property x.property⟩,
      Subtype.ext (left_dQ P u.property x.val)⟩)

theorem left_apply (i : ℤ) (u : P.weight 0) (z : cycles P i) :
    leftCohom P i u (cls P i z) = cls P i (leftCycle P i u z) := rfl

/-- If the degree-zero factor is a boundary, multiplication on every
graded cohomology group vanishes: the primitive on z is y*z. -/
theorem left_boundary (i : ℤ) (u : P.weight 0)
    {y : Λ} (hy : y ∈ P.weight (-1)) (e : P.dQ y = u.val) (x : Cohom P i) :
    leftCohom P i u x = 0 := by
  obtain ⟨z,rfl⟩ := cls_surjective P i x
  rw [left_apply,cls_zero]
  refine ⟨y*z.val,?_,?_⟩
  · rw [show i-1 = -1+i by omega]
    exact P.mul_grade hy z.property.1
  · rw [P.dQ_leibniz hy, e, LinearMap.mem_ker.mp z.property.2, mul_zero, smul_zero, add_zero]
    rfl

end
end HigherReconstruction.HHSemi
