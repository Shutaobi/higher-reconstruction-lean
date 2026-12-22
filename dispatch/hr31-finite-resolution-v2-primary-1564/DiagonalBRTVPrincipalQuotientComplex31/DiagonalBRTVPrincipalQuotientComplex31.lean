import HigherReconstruction.DiagonalBRTVKoszulQuotientCycleLift31
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The literal reduction of a P-cochain complex by the images of
multiplication by F. This computes the kernel of reduction degree by
degree. Identifying a particular exterior carrier after scalar change
with this quotient is a separate linear-comparison step. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulQuotientCycleLift31
open DiagonalTower (Cochain Chain)
universe u v
variable {P : Type u} [CommRing P]
variable (D : Cochain.{u,v} P) (F : P)

def principalRange31 (i : ℤ) : Submodule P (D.X i) :=
  LinearMap.range (F • (LinearMap.id : D.X i →ₗ[P] D.X i))

theorem mem_principalRange31 (i : ℤ) (x : D.X i) :
    x ∈ principalRange31 D F i ↔ ∃ a : D.X i, F • a = x :=
  Iff.rfl

abbrev principalQuotient31 (i : ℤ) : Type v :=
  D.X i ⧸ principalRange31 D F i

def principalQuotMk31 (i : ℤ) : D.X i →ₗ[P] principalQuotient31 D F i :=
  (principalRange31 D F i).mkQ

theorem principalQuotMk31_zero_iff (i : ℤ) (x : D.X i) :
    principalQuotMk31 D F i x = 0 ↔ ∃ a : D.X i, F • a = x :=
  (Submodule.Quotient.mk_eq_zero (principalRange31 D F i)).trans (mem_principalRange31 D F i x)

def principalQuotD31 (i : ℤ) : principalQuotient31 D F i →ₗ[P] principalQuotient31 D F (i+1) :=
  (principalRange31 D F i).liftQ (R₂:=P) (M₂:=principalQuotient31 D F (i+1)) (τ₁₂:=RingHom.id P)
    ((principalQuotMk31 D F (i+1)).comp (D.d i))
    (by
      intro x hx
      obtain ⟨a,rfl⟩ := (mem_principalRange31 D F i x).mp hx
      apply LinearMap.mem_ker.mpr
      change principalQuotMk31 D F (i+1) (D.d i (F • a)) = 0
      rw [map_smul (D.d i)]
      exact (principalQuotMk31_zero_iff D F (i+1) _).mpr ⟨D.d i a,rfl⟩)

theorem principalQuotD31_mk (i : ℤ) (x : D.X i) :
    principalQuotD31 D F i (principalQuotMk31 D F i x) =
      principalQuotMk31 D F (i+1) (D.d i x) := rfl

def principalQuotCochain31 : Cochain.{u,v} P where
  X := principalQuotient31 D F
  d := principalQuotD31 D F
  dd := by
    intro i y
    obtain ⟨x,rfl⟩ := (principalRange31 D F i).mkQ_surjective y
    change principalQuotD31 D F (i+1) (principalQuotD31 D F i (principalQuotMk31 D F i x)) = 0
    rw [principalQuotD31_mk, principalQuotD31_mk, D.dd, map_zero]

def principalQuotChain31 : Chain D (principalQuotCochain31 D F) where
  app := principalQuotMk31 D F
  comm := principalQuotD31_mk D F

theorem principalQuotReduction31 : Reduction F (principalQuotChain31 D F) where
  onto i := (principalRange31 D F i).mkQ_surjective
  ker := principalQuotMk31_zero_iff D F

#print axioms mem_principalRange31
#print axioms principalQuotMk31_zero_iff
#print axioms principalQuotD31_mk
#print axioms principalQuotCochain31
#print axioms principalQuotChain31
#print axioms principalQuotReduction31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulQuotientCycleLift31
end
