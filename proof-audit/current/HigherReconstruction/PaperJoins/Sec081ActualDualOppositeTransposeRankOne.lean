import HigherReconstruction.D5GeoMcKayDualMark
import HigherReconstruction.PaperJoins.Sec081OriginalCentralGammaFromIndependentMarkedEnd

/-! The actual transpose maps a reflexive section module's ordinary
endomorphism ring to the OPPOSITE endomorphism ring of its dual.
A literal rank-one projector is sent to the transposed rank-one
projector. No comparison or mark compatibility is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open MulOpposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 800000
variable {R W : Type u} [CommRing R] [AddCommGroup W] [Module R W]

def originalDualOppositeEndHom81 :
    Module.End R W →ₐ[R] (Module.End R (Module.Dual R W))ᵐᵒᵖ where
  toFun f := op (dualEndHom (S:=R) (X:=W) (op f))
  map_zero' := by
    apply unop_injective
    change dualEndHom (S:=R) (X:=W) 0 = 0
    exact map_zero _
  map_one' := by
    apply unop_injective
    change dualEndHom (S:=R) (X:=W) 1 = 1
    exact map_one _
  map_add' f g := by
    apply unop_injective
    change dualEndHom (S:=R) (X:=W) (op f + op g) =
      dualEndHom (S:=R) (X:=W) (op f) + dualEndHom (S:=R) (X:=W) (op g)
    exact map_add _ _ _
  map_mul' f g := by
    apply unop_injective
    change dualEndHom (S:=R) (X:=W) (op g * op f) =
      dualEndHom (S:=R) (X:=W) (op g) * dualEndHom (S:=R) (X:=W) (op f)
    exact map_mul _ _ _
  commutes' r := by
    apply unop_injective
    change dualEndHom (S:=R) (X:=W) (algebraMap R (Module.End R W)ᵐᵒᵖ r) =
      algebraMap R (Module.End R (Module.Dual R W)) r
    exact AlgHom.commutes _ _

variable [Module.IsReflexive R W]

def originalDualOppositeEndEquiv81 :
    Module.End R W ≃ₐ[R] (Module.End R (Module.Dual R W))ᵐᵒᵖ :=
  AlgEquiv.ofBijective originalDualOppositeEndHom81 (by
    constructor
    · intro f g h
      have h' : dualEndHom (S:=R) (X:=W) (op f) =
          dualEndHom (S:=R) (X:=W) (op g) := op_injective h
      exact op_injective ((dualEndHom_bijective (S:=R) (X:=W)).1 h')
    · intro h
      obtain ⟨f,hf⟩ := (dualEndHom_bijective (S:=R) (X:=W)).2 h.unop
      refine ⟨f.unop,?_⟩
      apply unop_injective
      change dualEndHom (S:=R) (X:=W) (op f.unop) = h.unop
      rw [op_unop]
      exact hf)

theorem originalDualOppositeRankOne81 (ell : W→ₗ[R]R) (v : W) :
    originalDualOppositeEndEquiv81 (originalMarkedRankOneOp81 ell v) =
      op (originalMarkedRankOneOp81 (LinearMap.applyₗ (R:=R) v) ell) := by
  apply unop_injective
  apply LinearMap.ext
  intro d
  apply LinearMap.ext
  intro x
  change d (ell x • v) = d v * ell x
  exact (d.map_smul (ell x) v).trans (mul_comm _ _)

#print axioms originalDualOppositeEndEquiv81
#print axioms originalDualOppositeRankOne81
end HigherReconstruction.D5ActualAffine
end
