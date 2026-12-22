import HigherReconstruction.DiagonalBRTVBoundedCoh
import HigherReconstruction.DiagonalBRTVQuotient

/-! The exact coefficient restriction on the native bounded source
along the fixed fibre π. The generator of K(P,F) acts by zero;
the existing R-complex and all underlying elements are unchanged. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def restrictNativeMap31 {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) :
    letI : Module (P k I) M := Module.compHom M s.π.toRingHom
    letI : Module (P k I) N := Module.compHom N s.π.toRingHom
    M →ₗ[P k I] N := by
  letI : Module (P k I) M := Module.compHom M s.π.toRingHom
  letI : Module (P k I) N := Module.compHom N s.π.toRingHom
  exact ⟨f.toAddMonoidHom,fun p x => f.map_smul (s.π p) x⟩

theorem restrictNativeMap_apply31 {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) (x : M) :
    restrictNativeMap31 s f x = f x := rfl

/-- Surjectivity of π recovers R-linearity on these two
restricted modules; no general Koszul module claim is made. -/
def recoverNativeMap31 {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N]
    (f : letI : Module (P k I) M := Module.compHom M s.π.toRingHom
         letI : Module (P k I) N := Module.compHom N s.π.toRingHom
         M →ₗ[P k I] N) : M →ₗ[R] N := by
  letI : Module (P k I) M := Module.compHom M s.π.toRingHom
  letI : Module (P k I) N := Module.compHom N s.π.toRingHom
  refine ⟨f.toAddMonoidHom,?_⟩
  intro r x
  obtain ⟨p,rfl⟩ := s.onto r
  exact f.map_smul p x

theorem restrictNativeMap_recover31 {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) :
    recoverNativeMap31 s (restrictNativeMap31 s f) = f := by
  apply LinearMap.ext
  intro x
  rfl

theorem restrictNativeFinite31 (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    letI : Module (P k I) M := Module.compHom M s.π.toRingHom
    Module.Finite (P k I) M := by
  letI : Module (P k I) M := Module.compHom M s.π.toRingHom
  obtain ⟨n,q,hq⟩ := Module.Finite.exists_fin' R M
  let p : (Fin n → P k I) →ₗ[P k I] M :=
    { toFun := fun x => q (fun i => s.π (x i))
      map_add' := by
        intro x y
        change q (fun i => s.π (x i+y i)) = q (fun i => s.π (x i)) + q (fun i => s.π (y i))
        exact
          (congrArg q (funext fun i => s.π.map_add (x i) (y i))).trans
            (q.map_add _ _)
      map_smul' := by
        intro a x
        change q (fun i => s.π (a*x i)) = s.π a • q (fun i => s.π (x i))
        exact (congrArg q (funext fun i => s.π.map_mul a (x i))).trans (q.map_smul _ _) }
  refine Module.Finite.of_surjective p ?_
  intro y
  obtain ⟨x,rfl⟩ := hq y
  choose z hz using (fun i : Fin n => s.onto (x i))
  exact ⟨z,congrArg q (funext hz)⟩

def restrictNativeCochain31 (A : Cochain.{u,u} R) : Cochain.{u,u} (P k I) where
  X := A.X
  group := A.group
  module i := Module.compHom (A.X i) s.π.toRingHom
  d i := restrictNativeMap31 s (A.d i)
  dd i x := A.dd i x

def restrictNativeBounded31 (A : BoundedCoh R) : BoundedCoh (P k I) where
  cochain := restrictNativeCochain31 s A.cochain
  finiteTerm i := by
    letI : Module.Finite R (A.cochain.X i) := A.finiteTerm i
    exact restrictNativeFinite31 s (A.cochain.X i)
  lower := A.lower
  upper := A.upper
  outside := A.outside

theorem restrictNativeF_acts_zero31 (A : BoundedCoh R) (i : ℤ)
    (x : (restrictNativeBounded31 s A).cochain.X i) : F • x = 0 := by
  change s.π F • (show A.cochain.X i from x) = 0
  rw [s.kill,zero_smul]

def restrictNativeChain31 {A B : Cochain.{u,u} R} (f : Chain A B) :
    Chain (restrictNativeCochain31 s A) (restrictNativeCochain31 s B) where
  app i := restrictNativeMap31 s (M:=A.X i) (N:=B.X i) (f.app i)
  comm i x := f.comm i (show A.X i from x)

theorem restrictNativeChain_quasi_iff31 {A B : Cochain.{u,u} R} (f : Chain A B) :
    Quasi (restrictNativeChain31 s f) ↔ Quasi f := by
  constructor
  · intro h
    exact ⟨fun n y hy => h.lift n y hy,fun n x hx hw => h.detect n x hx hw⟩
  · intro h
    exact ⟨fun n y hy => h.lift n y hy,fun n x hx hw => h.detect n x hx hw⟩

#print axioms restrictNativeMap_apply31
#print axioms restrictNativeMap_recover31
#print axioms restrictNativeFinite31
#print axioms restrictNativeBounded31
#print axioms restrictNativeF_acts_zero31
#print axioms restrictNativeChain31
#print axioms restrictNativeChain_quasi_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
