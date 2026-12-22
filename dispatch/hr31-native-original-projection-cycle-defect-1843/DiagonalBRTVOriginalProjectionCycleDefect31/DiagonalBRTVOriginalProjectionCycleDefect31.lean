import HigherReconstruction.DiagonalBRTVOriginalProjectionCycleSection31
import HigherReconstruction.DiagonalMoritaCompose
import HigherReconstruction.DiagonalEnrichedBoundaries

/-!
The two original projection laws lift to actual degree-minus-one
boundaries for the chosen closed representatives, at every original
ordinary stalk label. This is the arity-two defect, not a strictly
multiplicative chain functor or a higher coherence claim.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open DiagonalClasses (cycles cls cls_eq)
open DiagonalEnriched (boundary_at)
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
variable (S : Singularity k R)
local notation "T₀" => S.model.dg
local notation "ι" => S.coh.atModule

theorem originalProjectionCycle_mul_boundary31 {M N P : Coh R}
    (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] P.M) :
    ∃ h : ((T₀).hom (ι M) (ι P)).X (-1), ((T₀).hom (ι M) (ι P)).d (-1) h =
      (originalProjectionCycle31 S (M:=M) (N:=P) (g.comp f)).val -
      (T₀).m (a:=ι M) (b:=ι N) (c:=ι P) (zero_add (0:ℤ))
         (originalProjectionCycle31 S (M:=N) (N:=P) g).val
         (originalProjectionCycle31 S (M:=M) (N:=N) f).val := by
  let D := (T₀).hom (ι M) (ι P)
  let x := originalProjectionCycle31 S (M:=M) (N:=P) (g.comp f)
  let y := originalProjectionCycle31 S (M:=N) (N:=P) g
  let z := originalProjectionCycle31 S (M:=M) (N:=N) f
  let w := Table.zcomp T₀ (zero_add (0:ℤ)) y z
  have he : cls D 0 x = cls D 0 w := by
    calc
      _ = S.coh.fromMap (M:=M) (N:=P) (g.comp f) := originalProjectionCycle_cls31 S (g.comp f)
      _ = (T₀).comp (zero_add (0:ℤ)) (S.coh.fromMap (M:=N) (N:=P) g)
            (S.coh.fromMap (M:=M) (N:=N) f) := S.coh.mul f g
      _ = (T₀).comp (zero_add (0:ℤ)) (cls ((T₀).hom (ι N) (ι P)) 0 y)
            (cls ((T₀).hom (ι M) (ι N)) 0 z) := by
        rw [show cls ((T₀).hom (ι N) (ι P)) 0 y = S.coh.fromMap (M:=N) (N:=P) g from
              originalProjectionCycle_cls31 S g,
            show cls ((T₀).hom (ι M) (ι N)) 0 z = S.coh.fromMap (M:=M) (N:=N) f from
              originalProjectionCycle_cls31 S f]
      _ = _ := Table.comp_cls T₀ (zero_add (0:ℤ)) y z
  exact (boundary_at (D:=D) (n:=(-1:ℤ)) (x.val - w.val)).mp ((cls_eq x w).mp he)

theorem originalProjectionCycle_unit_boundary31 (M : Coh R) :
    ∃ h : ((T₀).hom (ι M) (ι M)).X (-1), ((T₀).hom (ι M) (ι M)).d (-1) h =
      (originalProjectionCycle31 S (M:=M) (N:=M) LinearMap.id).val - (T₀).id (ι M) := by
  let D := (T₀).hom (ι M) (ι M)
  let x := originalProjectionCycle31 S (M:=M) (N:=M) LinearMap.id
  let y : cycles D 0 := ⟨(T₀).id (ι M),(T₀).closed (ι M)⟩
  have he : cls D 0 x = cls D 0 y :=
    (originalProjectionCycle_cls31 S (LinearMap.id : M.M →ₗ[R] M.M)).trans (S.coh.one M)
  exact (boundary_at (D:=D) (n:=(-1:ℤ)) (x.val - y.val)).mp ((cls_eq x y).mp he)

#print axioms originalProjectionCycle_mul_boundary31
#print axioms originalProjectionCycle_unit_boundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
