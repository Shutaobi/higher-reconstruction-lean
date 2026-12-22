import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Prod

/-! An identity contraction of a genuinely odd differential on a
split parity object gives the actual odd homotopy, by reading the two
off-diagonal components. No division by two, and no assumption that
the initially chosen ungraded homotopy was odd. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
universe u v
variable {R : Type u} [CommRing R] {E O : Type v}
  [AddCommGroup E] [AddCommGroup O] [Module R E] [Module R O]

def epParityDifferential31 (d₀ : E →ₗ[R] O) (d₁ : O →ₗ[R] E) : Module.End R (E × O) where
  toFun x := (d₁ x.2,d₀ x.1)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

def epOddHomotopyAtEven31 (H : Module.End R (E × O)) : E →ₗ[R] O where
  toFun x := (H (x,0)).2
  map_add' x y := by
    have h := congrArg Prod.snd (H.map_add (x,0) (y,0))
    simpa using h
  map_smul' r x := by
    have h := congrArg Prod.snd (map_smul H r (x,0))
    simpa using h

def epOddHomotopyAtOdd31 (H : Module.End R (E × O)) : O →ₗ[R] E where
  toFun x := (H (0,x)).1
  map_add' x y := by
    have h := congrArg Prod.fst (H.map_add (0,x) (0,y))
    simpa using h
  map_smul' r x := by
    have h := congrArg Prod.fst (map_smul H r (0,x))
    simpa using h

theorem epOddHomotopy_components31 (d₀ : E →ₗ[R] O) (d₁ : O →ₗ[R] E)
    (H : Module.End R (E × O))
    (h : epParityDifferential31 d₀ d₁ * H + H * epParityDifferential31 d₀ d₁ = 1) :
    d₁.comp (epOddHomotopyAtEven31 H) + (epOddHomotopyAtOdd31 H).comp d₀ = LinearMap.id ∧
      d₀.comp (epOddHomotopyAtOdd31 H) + (epOddHomotopyAtEven31 H).comp d₁ = LinearMap.id := by
  constructor
  · apply LinearMap.ext
    intro x
    have eq := congrArg Prod.fst (LinearMap.congr_fun h (x,0))
    change d₁ ((H (x,0)).2) + (H (d₁ 0,d₀ x)).1 = x at eq
    rw [map_zero d₁] at eq
    exact eq
  · apply LinearMap.ext
    intro x
    have eq := congrArg Prod.snd (LinearMap.congr_fun h (0,x))
    change d₀ ((H (0,x)).1) + (H (d₁ x,d₀ 0)).2 = x at eq
    rw [map_zero d₀] at eq
    exact eq

theorem epParityContractible_of_contraction31 (d₀ : E →ₗ[R] O) (d₁ : O →ₗ[R] E)
    (h : ∃ H : Module.End R (E × O),
      epParityDifferential31 d₀ d₁ * H + H * epParityDifferential31 d₀ d₁ = 1) :
    ∃ h₀ : E →ₗ[R] O, ∃ h₁ : O →ₗ[R] E,
      d₁.comp h₀ + h₁.comp d₀ = LinearMap.id ∧
      d₀.comp h₁ + h₀.comp d₁ = LinearMap.id := by
  obtain ⟨H,hH⟩ := h
  exact ⟨epOddHomotopyAtEven31 H,epOddHomotopyAtOdd31 H,epOddHomotopy_components31 d₀ d₁ H hH⟩

#print axioms epOddHomotopy_components31
#print axioms epParityContractible_of_contraction31
end HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
end
