import HigherReconstruction.KDConjugate
import HigherReconstruction.KDStable
import HigherReconstruction.KDCoefficient

/-! Read the fixed Booth arrow before and after the specified conjugation. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.ExactImage
open Periodic Periodic.Cat Periodic.Cat.DG Standard HHPrimitive.COS
attribute [local instance] Cat.finite_prod
universe u v
set_option maxHeartbeats 1250000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 120000
variable {k T M : Type u} [Field k] [CommRing T]
  [AddCommGroup M] [Module T M] [Module.Finite T M]
  {O : Type v} {D : Cat.{u} O}
  {Γ : ∀ (U : Type u) [AddCommGroup U] [Module T U] [Module.Finite T U], O}
  (F : ExactImage T D Γ) (free : D.IsZero (Γ T))

open PeifferBar.Adjoined
variable {V : Type u} [AddCommGroup V] [Module T V] [Module.Finite T V]
  [Enriched k D] [Algebra k T] [Module k M] [IsScalarTower k T M]
  {Y : O} (B : DG k D) (e : V ≃ₗ[T] (T × M)) (s : D.Iso Y (Γ V) 0)
  (b : Booth (full ((C T M).data k)) (B.endDG Y))
local notation "W₀" => Corner.data (C T M) k

/-- Only the action on actual Λ coefficients is specified. -/
def Coefficients : Prop := ∀ a : Module.End T (T × M),
  s.transport 0 (B.cohom Y Y 0 (b.xi.onH 0 (coefficient W₀ a))) =
    F.conjugated e a

def forgetColumn : D.Iso Y (Γ M) 0 :=
  s.comp (F.erase free e) (zero_add 0)

theorem read_column (h : F.Coefficients B e s b) (x : H (full W₀) 0) :
    (F.forgetColumn free e s).transport 0 (B.cohom Y Y 0 (b.xi.onH 0 x)) =
      F.stableClass ((actual k).symm (fullH0 W₀ x)) := by
  obtain ⟨a,rfl⟩ := coefficient_onto W₀ x
  rw [forgetColumn,Iso.transport_comp,h,coefficient_read]
  apply Subtype.ext
  exact (F.erase_action free e a).trans (F.clipped k free a).symm

theorem path_read (h : F.Coefficients B e s b) (x : H (full W₀) 0) :
    B.cohom (Γ M) (Γ M) 0
      ((Interval.path B (F.forgetColumn free e s)).equiv 0 (b.xi.onH 0 x)) =
      F.stableClass ((actual k).symm (fullH0 W₀ x)) :=
  (Interval.path_H B _ _ _).symm.trans (F.read_column free B e s b h x)

include free in
theorem stable_bijective (h : F.Coefficients B e s b) :
    Function.Bijective (F.stableClass (M:=M)) := by
  let p := (actual (T:=T) (M:=M) k).symm.toLinearEquiv
  let q := (fullH0 W₀).trans p
  apply (Function.Bijective.of_comp_iff _ q.bijective).mp
  have r : F.stableClass (M:=M) ∘ q =
      ((F.forgetColumn free e s).transport 0) ∘ (B.cohom Y Y 0) ∘ (b.xi.onH 0) :=
    funext fun x => (F.read_column free B e s b h x).symm
  rw [r]
  exact ((F.forgetColumn free e s).transport 0).bijective.comp
    ((B.cohom Y Y 0).bijective.comp (b.comparison 0 le_rfl))

#print axioms read_column
#print axioms path_read
#print axioms stable_bijective

end HigherReconstruction.FiniteQuotient.ExactImage
