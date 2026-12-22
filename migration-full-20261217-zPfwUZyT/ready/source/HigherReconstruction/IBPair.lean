import HigherReconstruction.HJClass
import HigherReconstruction.IBHom

/-!
# Every kernel of a matrix on a two-regular module is two-regular
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 32000
variable {R : Type u} [CommRing R] {U X Y : Type u}
    [AddCommGroup U] [Module R U] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]
attribute [local instance] right_action
local notation "D" => (Module.End R U)ᵐᵒᵖ


open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open HigherReconstruction.D5Contact.Formal.Geometry
open Recognition.Periodic.Depth

variable {x y : R}

theorem pair_power (h : Pair x y U) {n : ℕ} : Pair x y (Fin n → U) := by
  refine ⟨fun a b e => funext fun i => h.first (congrFun e i),?_⟩
  intro a b e
  choose v hv using fun i => h.second (a i) (b i) (congrFun e i)
  exact ⟨v,funext hv⟩

theorem pair_kernel (h : Pair x y X) (g : Cech.Time.Regular x Y)
    (f : X →ₗ[R] Y) : Pair x y (LinearMap.ker f) := by
  constructor
  · intro a b e
    exact Subtype.ext (h.first (congrArg Subtype.val e))
  · intro a b e
    obtain ⟨d,hd⟩ := h.second a.val b.val (congrArg Subtype.val e)
    have z : f d = 0 := g (by
      change x • f d = x • (0:Y)
      rw [←map_smul,hd,show f a.val = 0 from a.property,smul_zero])
    exact ⟨⟨d,z⟩,Subtype.ext hd⟩

theorem pair_weak (a : Pair x y X) : Weak X [y,x] := by
  refine ⟨⟨trivial,fun z hz => (nil z).mpr ?_⟩,fun z hz => (one_part z).mpr ?_⟩
  · exact a.first (((nil _).mp hz).trans (smul_zero _).symm)
  · obtain ⟨b,hb⟩ := (one_part _).mp hz
    exact a.second _ _ hb.symm

#print axioms pair_power
#print axioms pair_kernel
#print axioms pair_weak

end HigherReconstruction.FiniteQuotient.Central

