import HigherReconstruction.DiagonalBRTVNativeKoszulCategory31
import HigherReconstruction.DiagonalBRTVNativeTermwiseSES31
import HigherReconstruction.FCBound

/-! The actual termwise kernel of a strict K(P,F)-map on bounded
coherent complexes, with inherited d and ε on the same carrier.
Neither coherence nor the lowering of the P free-syzygy bound
depends on an assumed dg quotient comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh
open DiagonalTower (Cochain Chain)
open FiniteQuotient.Recognition.Periodic (Bound bound_step cover)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (p : A ⟶ B)
set_option maxRecDepth 4700

def actualKoszulKernelCochain31 : Cochain.{u,u} (P k I) where
  X i := LinearMap.ker (p.val.app i)
  d i := ((A.base.cochain.d i).comp (LinearMap.ker (p.val.app i)).subtype).codRestrict
    (LinearMap.ker (p.val.app (i+1))) (fun x => by
      change p.val.app (i+1) (A.base.cochain.d i x.val) = 0
      rw [← p.val.comm,x.property,map_zero])
  dd i x := Subtype.ext (A.base.cochain.dd i x.val)

variable [IsNoetherianRing (P k I)]

def actualKoszulKernelBase31 : BoundedCoh (P k I) where
  cochain := actualKoszulKernelCochain31 p
  finiteTerm i := by
    letI : Module.Finite (P k I) (A.base.cochain.X i) := A.base.finiteTerm i
    change Module.Finite (P k I) (LinearMap.ker (p.val.app i))
    infer_instance
  lower := A.base.lower
  upper := A.base.upper
  outside i h := by
    letI : Subsingleton (A.base.cochain.X i) := A.base.outside i h
    change Subsingleton (LinearMap.ker (p.val.app i))
    infer_instance

theorem actualKoszulKernel_cast31 {i j : ℤ} (e : i=j) (x : (actualKoszulKernelBase31 p).cochain.X i) :
    (castComponent (actualKoszulKernelBase31 p) e x).val = castComponent A.base e x.val := by
  cases e
  rfl

def actualKoszulKernelH31 : Homogeneous (actualKoszulKernelBase31 p) (actualKoszulKernelBase31 p) (-1) :=
  fun i => ((A.action.h i).comp (LinearMap.ker (p.val.app i)).subtype).codRestrict
    (LinearMap.ker (p.val.app (target i (-1)))) (fun x => by
      change p.val.app (target i (-1)) (A.action.h i x.val) = 0
      rw [p.property,x.property,map_zero])

theorem actualKoszulKernelH_read31 (i : ℤ) (x : (actualKoszulKernelBase31 p).cochain.X i) :
    (actualKoszulKernelH31 p i x).val = A.action.h i x.val := rfl

theorem actualKoszulKernelH_sq31 : compose (actualKoszulKernelH31 p) (actualKoszulKernelH31 p) = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (compose (actualKoszulKernelH31 p) (actualKoszulKernelH31 p) i x).val = 0
  rw [compose_eval,actualKoszulKernel_cast31,actualKoszulKernelH_read31,actualKoszulKernelH_read31]
  exact LinearMap.congr_fun (congrFun A.action.hsq i) x.val

theorem actualKoszulKernel_dh31 :
    delta (-1) (actualKoszulKernelH31 p) = F • idHom (actualKoszulKernelBase31 p) := by
  funext i
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (delta (-1) (actualKoszulKernelH31 p) i x).val = F • x.val
  rw [delta_eval]
  change (castComponent (actualKoszulKernelBase31 p) (postDegree i (-1))
      ((actualKoszulKernelBase31 p).cochain.d (target i (-1)) (actualKoszulKernelH31 p i x))).val -
    degreeSign (P k I) (-1) • (castComponent (actualKoszulKernelBase31 p) (preDegree i (-1))
      (actualKoszulKernelH31 p (i+1) ((actualKoszulKernelBase31 p).cochain.d i x))).val = F • x.val
  rw [actualKoszulKernel_cast31,actualKoszulKernel_cast31]
  exact LinearMap.congr_fun (congrFun A.action.dh i) x.val

def actualKoszulStrictKernel31 : KoszulBounded31 F where
  base := actualKoszulKernelBase31 p
  action := ⟨actualKoszulKernelH31 p,actualKoszulKernelH_sq31 p,actualKoszulKernel_dh31 p⟩

def actualKoszulStrictKernelIn31 : actualKoszulStrictKernel31 p ⟶ A :=
  ⟨{app := fun i => (LinearMap.ker (p.val.app i)).subtype, comm := fun _ _ => rfl},fun _ _ => rfl⟩

theorem actualKoszulStrictKernel_SES31 (h : ∀ i, Function.Surjective (p.val.app i)) :
    NativeTermwiseSES31 (actualKoszulStrictKernelIn31 p).val p.val where
  kill _ x := x.property
  inject _ := Subtype.val_injective
  onto := h
  kernel _ x hx := ⟨⟨x,hx⟩,rfl⟩

theorem actualKoszulStrictKernel_bound31 {n : ℕ}
    (h : ∀ i, Bound (P k I) (n+1) (B.base.cochain.X i))
    (hfree : ∀ i, Module.Free (P k I) (A.base.cochain.X i))
    (honto : ∀ i, Function.Surjective (p.val.app i)) (i : ℤ) :
    Bound (P k I) n ((actualKoszulStrictKernel31 p).base.cochain.X i) := by
  letI : Module.Finite (P k I) (A.base.cochain.X i) := A.base.finiteTerm i
  letI : Module.Free (P k I) (A.base.cochain.X i) := hfree i
  let q := p.val.app i
  letI : Module.Finite (P k I) (LinearMap.ker q) := by
    change Module.Finite (P k I) (LinearMap.ker (p.val.app i))
    infer_instance
  change Bound (P k I) n (LinearMap.ker q)
  exact bound_step (N:=LinearMap.ker q) (h i) (cover q (honto i))

#print axioms actualKoszulKernelBase31
#print axioms actualKoszulKernelH_read31
#print axioms actualKoszulKernelH_sq31
#print axioms actualKoszulKernel_dh31
#print axioms actualKoszulStrictKernel31
#print axioms actualKoszulStrictKernel_SES31
#print axioms actualKoszulStrictKernel_bound31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
