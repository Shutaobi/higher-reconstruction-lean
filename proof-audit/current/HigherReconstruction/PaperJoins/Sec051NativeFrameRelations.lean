import HigherReconstruction.PaperJoins.Sec051OriginalSyzygyQuotient
import HigherReconstruction.D5GeoIWExact

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4500
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre.Frame.FrameBridgePC
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity Through
open HigherReconstruction.OriginalSyzygyQuotientPC
open scoped TensorProduct
universe u

abbrev kernelStableModel (T X N : Type u) [CommRing T] [AddCommGroup X] [Module T X]
    [AddCommGroup N] [Module T N] :=
  (X →ₗ[T] N) ⧸ LinearMap.range (E T X N)

theorem kernelStableModel_eq (T X N : Type u) [CommRing T] [AddCommGroup X] [Module T X]
    [AddCommGroup N] [Module T N] : kernelStableModel T X N = stableHom T X N := rfl

section FactorRelation
variable (R X Y : Type u) [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]

theorem range_iff_via (f : X →ₗ[R] Y) : f ∈ LinearMap.range (E R X Y) ↔ Via f := by
  classical
  constructor
  · intro hf
    obtain ⟨I,hI,i,o,h⟩ := (range_iff_factors R X Y f).mp hf
    letI : Finite I := hI
    letI : Fintype I := Fintype.ofFinite I
    let B : Module.Basis I R (I → R) := Module.Basis.ofEquivFun (LinearEquiv.refl R _)
    exact ⟨I → R,inferInstance,inferInstance,Module.Free.of_basis B,Module.Finite.of_basis B,
      i,o,fun z => LinearMap.congr_fun h z⟩
  · rintro ⟨P,hAdd,hMod,hFree,hFin,i,o,h⟩
    letI := hAdd
    letI := hMod
    letI := hFree
    letI := hFin
    let B := Module.Free.chooseBasis R P
    refine ⟨(o.rTensor (X →ₗ[R] R)) (toTensor R X B i),?_⟩
    rw [E_left,E_toTensor]
    exact LinearMap.ext h

theorem nativeNulls_eq_range : nulls R X Y = LinearMap.range (E R X Y) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun x hx => (range_iff_via R X Y x).mpr hx)
  · exact fun x hx => Submodule.subset_span ((range_iff_via R X Y x).mp hx)

variable {Y} {N : Type u} [AddCommGroup N] [Module R N]
def postEquiv (e : Y ≃ₗ[R] N) : (X →ₗ[R] Y) ≃ₗ[R] (X →ₗ[R] N) where
  toFun f := e.toLinearMap.comp f
  invFun g := e.symm.toLinearMap.comp g
  left_inv f := LinearMap.ext (fun x => e.symm_apply_apply (f x))
  right_inv g := LinearMap.ext (fun x => e.apply_symm_apply (g x))
  map_add' f g := LinearMap.ext (fun x => map_add e (f x) (g x))
  map_smul' c f := LinearMap.ext (fun x => map_smul e c (f x))

theorem post_mem_range_iff (e : Y ≃ₗ[R] N) (f : X →ₗ[R] Y) :
    f ∈ LinearMap.range (E R X Y) ↔ e.toLinearMap.comp f ∈ LinearMap.range (E R X N) := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨(e.toLinearMap.rTensor _) t,E_left R X _ t⟩
  · rintro ⟨t,ht⟩
    refine ⟨(e.symm.toLinearMap.rTensor _) t,?_⟩
    rw [E_left,ht]
    exact LinearMap.ext (fun x => e.symm_apply_apply (f x))
end FactorRelation

section Quotients
variable {R L N : Type u} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N]

def nativeQuotientEquiv (e : L ≃ₗ[R] N) (U : Submodule R L) (V : Submodule R N)
    (h : ∀ x, x ∈ U ↔ e x ∈ V) : (L ⧸ U) ≃ₗ[R] (N ⧸ V) where
  toLinearMap := U.mapQ V e.toLinearMap (by intro x hx; exact (h x).mp hx)
  invFun := V.mapQ U e.symm.toLinearMap (by
    intro y hy
    apply (h (e.symm y)).mpr
    rw [LinearEquiv.apply_symm_apply]
    exact hy)
  left_inv t := by
    obtain ⟨x,rfl⟩ := U.mkQ_surjective t
    exact congrArg U.mkQ (e.symm_apply_apply x)
  right_inv t := by
    obtain ⟨y,rfl⟩ := V.mkQ_surjective t
    exact congrArg V.mkQ (e.apply_symm_apply y)
end Quotients

section NativeFrame
variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n} (U : Frame F M)

def syzKer : U.syz ≃ₗ[R] LinearMap.ker U.cover.p :=
  LinearEquiv.ofBijective (U.cover.i.codRestrict (LinearMap.ker U.cover.p) U.cover.zero)
    ⟨by
      intro x y hxy
      have eqi : U.cover.i x = U.cover.i y :=
        congrArg (fun w : LinearMap.ker U.cover.p => (w.val : Fin n → R)) hxy
      exact U.cover.inj eqi,fun v => by
      obtain ⟨x,hx⟩ := (U.cover.exactness v.val).mp v.property
      exact ⟨x,Subtype.ext hx⟩⟩

theorem syzKer_val (x : U.syz) : (syzKer U x).val = U.cover.i x := rfl

theorem syzKer_inv_val (z : LinearMap.ker U.cover.p) :
    U.cover.i ((syzKer U).symm z) = z.val :=
  congrArg Subtype.val ((syzKer U).apply_symm_apply z)

def frameOmega (a : Module.End R M) (g : Module.End R (Fin n → R))
    (hg : U.cover.p.comp g = a.comp U.cover.p) : Module.End R U.syz :=
  ((syzKer U).symm.toLinearMap.comp (omega R U.cover.p U.cover.p a g hg)).comp (syzKer U).toLinearMap

theorem frameOmega_square (a : Module.End R M) (g : Module.End R (Fin n → R))
    (hg : U.cover.p.comp g = a.comp U.cover.p) :
    g.comp U.cover.i = U.cover.i.comp (frameOmega U a g hg) := by
  apply LinearMap.ext
  intro z
  exact (syzKer_inv_val U (omega R U.cover.p U.cover.p a g hg (syzKer U z))).symm

theorem frameOmega_conjugate (a : Module.End R M) (g : Module.End R (Fin n → R))
    (hg : U.cover.p.comp g = a.comp U.cover.p) (v : LinearMap.ker U.cover.p) :
    frameOmega U a g hg ((syzKer U).symm v) =
      (syzKer U).symm (omega R U.cover.p U.cover.p a g hg v) := by
  change (syzKer U).symm (omega R U.cover.p U.cover.p a g hg
    (syzKer U ((syzKer U).symm v))) = _
  rw [LinearEquiv.apply_symm_apply]

#print axioms range_iff_via
#print axioms nativeNulls_eq_range
#print axioms syzKer
#print axioms frameOmega_square
end NativeFrame
end Fibre.Frame.FrameBridgePC
end HigherReconstruction.D5Contact.Formal.Geometry
end
