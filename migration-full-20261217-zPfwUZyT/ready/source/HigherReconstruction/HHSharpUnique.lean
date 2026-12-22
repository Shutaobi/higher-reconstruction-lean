import HigherReconstruction.HHSharpExt
import HigherReconstruction.HHSharpLaurent
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The residue field exhausts all simple right modules in both examples.

This argument does not assume finite k-dimension or a list of simples.
A nonzero vector is cyclic, so a radical element acting nontrivially
would give a unit killing that vector.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

namespace Unique
open MulOpposite

variable (e : R →ₐ[k] k)
def Local : Prop := ∀ a, e a ≠ 0 → IsUnit a

theorem field_local (k : Type u) [Field k] : Local (AlgHom.id k k) :=
  fun _ h => isUnit_iff_ne_zero.mpr h

theorem power_local (k : Type u) [Field k] : Local (Laurent.residue k) :=
  fun _ h => MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

variable (loc : Local e) (S : Type u) [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S]
  [IsScalarTower k Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]

omit [Module k S] [IsScalarTower k Rᵐᵒᵖ S] in
include loc in
theorem kill (r : R) (z : e r = 0) (s : S) : op r • s = 0 := by
  by_contra ne
  obtain ⟨a,ha⟩ := IsSimpleModule.toSpanSingleton_surjective Rᵐᵒᵖ ne s
  change a • (op r • s) = s at ha
  have h : op (1-r*a.unop) • s = 0 := by
    rw [op_sub,op_one,op_mul,op_unop,sub_smul,one_smul,mul_smul,ha,sub_self]
  have u := loc (1-r*a.unop) (by rw [map_sub,map_mul,z,zero_mul,map_one,sub_zero];exact one_ne_zero)
  obtain ⟨b,hb⟩ := u.exists_right_inv
  have q : s = 0 := by
    have p := congrArg (fun x : S => op b • x) h
    change op b • op (1-r*a.unop) • s = op b • (0:S) at p
    rw [← mul_smul,← op_mul,hb,op_one,one_smul,smul_zero] at p
    exact p
  exact ne (by rw [q,smul_zero])

include loc in
theorem act (r : R) (s : S) : (rightAct k R S).act r s = e r • s := by
  have f := kill e loc S (r - algebraMap k R (e r))
    (by rw [map_sub,e.commutes];exact sub_self _) s
  rw [op_sub,sub_smul] at f
  exact (sub_eq_zero.mp f).trans (IsScalarTower.algebraMap_smul Rᵐᵒᵖ (e r) s)

include loc in
theorem cyclic (s : S) (h : s ≠ 0) :
    Function.Bijective (LinearMap.toSpanSingleton k S s) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    exact fun _ e => (smul_eq_zero.mp e).resolve_right h
  · intro v
    obtain ⟨a,ha⟩ := IsSimpleModule.toSpanSingleton_surjective Rᵐᵒᵖ h v
    exact ⟨e a.unop,(act e loc S a.unop s).symm.trans ha⟩

def scalarIso : S ≃ₗ[k] k := by
  haveI := IsSimpleModule.nontrivial Rᵐᵒᵖ S
  let s := (exists_ne (0:S)).choose
  exact (LinearEquiv.ofBijective _ (cyclic e loc S s (exists_ne (0:S)).choose_spec)).symm

end Unique

end HigherReconstruction.HHSharp
