import HigherReconstruction.PeifferKoszulPoint

/-! # Direct sign Ext³ via the skew Koszul last column -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient MulOpposite
universe u
variable {k S Λ F : Type u} [Field k] [CommRing S] [Algebra k S]
  [Ring Λ] [Algebra k Λ] {r : Reflection k S} {W : IdempotentWords k Λ}
  [AddCommGroup F] [Module k F] [Module S F]

open RegularOps PeifferBar.NCCR
namespace Auslander
variable (Y : Auslander W r) {V : Type u} [AddCommGroup V] [Module k V]
  [Module Λᵐᵒᵖ V] [IsScalarTower k Λᵐᵒᵖ V] (hv : Y.AtSign V)

def signEval :
    letI := Y.skewAction r.signSemi
    letI := Y.skewTower r.signSemi
    (S →ₗ[Λᵐᵒᵖ] V) ≃ₗ[k] V := by
  letI := Y.skewAction r.signSemi
  letI := Y.skewTower r.signSemi
  exact {
    toFun := fun f => f 1
    invFun := Y.signHom hv
    left_inv := by
      intro f
      apply LinearMap.ext
      intro x
      change r.originMap x • f 1 = f x
      have e : Y.coefficients x • (1:S) = x :=
        (Y.acting_coeff r.signSemi x 1).trans (mul_one _)
      rw [←Y.point_coeff,←hv,←map_smul,e]
    right_inv := fun v => show r.originMap 1 • v = v by rw [map_one,one_smul]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

variable [NeZero (2:k)]
include hv in
omit [IsScalarTower k Λᵐᵒᵖ V] in
theorem last_zero :
    letI := Y.skewAction r.signSemi.wedge
    ∀ (g : Three S →ₗ[Λᵐᵒᵖ] V) (x : S), g (-(r.b*x),r.a*x,r.axisVar*x) = 0 := by
  letI := Y.skewAction r.signSemi.wedge
  intro g x
  have formula (a : S) (p : Three S) :
      g (a • p) = r.originMap a • g p := by
    have e : Y.coefficients a • p = a • p := Y.acting_coeff _ _ _
    rw [←e,map_smul,hv,Y.point_coeff]
  have decomp : (-(r.b*x),r.a*x,r.axisVar*x) =
      r.b • (-x,(0:S),(0:S)) + r.a • ((0:S),x,(0:S)) +
      r.axisVar • ((0:S),(0:S),x) := by ext <;> simp
  rw [decomp,map_add,map_add,formula,formula,formula,r.origin_b,r.origin_a,
    r.origin_axisVar,zero_smul,zero_smul,zero_smul,add_zero,add_zero]

variable [Nontrivial Λ]
    {X : Type u} [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]

include hv in
theorem ext_sign (P : r.Axes) (stable : r.σ r.axisVar = r.axisVar)
    (hx : Y.AtSign X) (v : X) (nv : v ≠ 0) (gen : ∀ x : X, ∃ c : k, c • v = x) :
    Nonempty (Ext k Λ X V 3 ≃ₗ[k] V) := by
  letI := Y.skewAction r.signSemi
  letI := Y.skewAction r.signSemi.wedge
  letI := Y.skewTower r.signSemi
  letI := Y.skewTower r.signSemi.wedge
  obtain ⟨q,onto,ker⟩ := (Y.signAug hx P v nv gen).top (Reflection.orient_sign P stable) V
  have inj : Function.Injective q := by
    intro f f' eq
    apply sub_eq_zero.mp
    obtain ⟨g,e⟩ := (ker (f-f')).mp (by rw [map_sub,eq,sub_self])
    exact LinearMap.ext fun x => (e x).symm.trans (Y.last_zero hv g x)
  exact ⟨(LinearEquiv.ofBijective q ⟨inj,onto⟩).symm.trans (Y.signEval hv)⟩

#print axioms signEval
#print axioms last_zero
#print axioms ext_sign
end Auslander
end HigherReconstruction.ResidueDual.Node
