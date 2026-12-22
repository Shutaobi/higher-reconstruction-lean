import HigherReconstruction.DiagonalBRTVHull
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! §3.2: degreewise finiteness along actual representable cones,
with no claim on the size of the raw complexes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.FiniteCone
open DiagonalTower DiagonalEnriched DiagonalClasses DiagonalTriangle
universe u v
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000
variable {k : Type u} [Field k] {D E : Cochain.{u,v} k} (f : Chain D E) (n : ℤ)

def enter : Chain E (mappingCone f) where
  app _ := LinearMap.prod LinearMap.id 0
  comm j x := by
    apply Prod.ext
    · change E.d j x + f.app (j+1) 0 = E.d j x
      rw [map_zero,add_zero]
    · change -D.d (j+1) 0 = 0
      rw [map_zero,neg_zero]

def last : cycles (mappingCone f) n →ₗ[k] cycles D (n+1) :=
  ((LinearMap.snd k (E.X n) (D.X (n+1))).comp (cycles (mappingCone f) n).subtype).codRestrict
    (cycles D (n+1)) (by
      intro x
      have h : -D.d (n+1) x.val.2 = 0 :=
        congrArg Prod.snd (show (mappingCone f).d n x.val = 0 from x.property)
      exact neg_eq_zero.mp h)

def exit : H (mappingCone f) n →ₗ[k] H D (n+1) :=
  (exacts (mappingCone f) n).mapQ (exacts D (n+1)) (last f n) (by
    intro x hx
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, n=j+1 := ⟨n-1,by omega⟩
    obtain ⟨y,hy⟩ := (boundary_at _).mp
      (show x.val ∈ boundaries (mappingCone f) (j+1) from hx)
    apply (boundary_at _).mpr
    refine ⟨-y.2,?_⟩
    rw [map_neg]
    exact congrArg Prod.snd hy)

theorem range_ker : LinearMap.range (onH (enter f) n) = LinearMap.ker (exit f n) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := (exacts E n).mkQ_surjective y
    change cls D (n+1) (last f n (onCycles (enter f) n y)) = 0
    rw [show last f n (onCycles (enter f) n y) = 0 from Subtype.ext rfl,map_zero]
  · obtain ⟨j,rfl⟩ : ∃ j : ℤ, n=j+1 := ⟨n-1,by omega⟩
    obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
    intro hx
    have h : last f (j+1) x ∈ exacts D (j+1+1) :=
      (Submodule.Quotient.mk_eq_zero _).mp (show cls D _ (last f (j+1) x) = 0 from hx)
    obtain ⟨w,hw⟩ := (boundary_at _).mp
      (show x.val.2 ∈ boundaries D (j+1+1) from h)
    have p : E.d (j+1) x.val.1 + f.app (j+1+1) x.val.2 = 0 :=
      congrArg Prod.fst (show (mappingCone f).d (j+1) x.val = 0 from x.property)
    let z : cycles E (j+1) :=
      ⟨x.val.1 + f.app (j+1) w, by
        change E.d (j+1) (x.val.1 + f.app (j+1) w) = 0
        rw [map_add,f.comm,hw,p]⟩
    refine ⟨cls E _ z,?_⟩
    rw [onH_cls]
    apply (cls_eq _ _).mpr
    apply (boundary_at _).mpr
    refine ⟨(0,w),?_⟩
    apply Prod.ext
    · change E.d j 0 + f.app (j+1) w = x.val.1 + f.app (j+1) w - x.val.1
      rw [map_zero,zero_add,add_sub_cancel_left]
    · change -D.d (j+1) w = 0 - x.val.2
      rw [hw,zero_sub]

theorem finite (hE : FiniteDimensional k (H E n)) (hD : FiniteDimensional k (H D (n+1))) :
    FiniteDimensional k (H (mappingCone f) n) := by
  haveI := isNoetherian_of_range_eq_ker _ _ (range_ker f n)
  exact Module.IsNoetherian.finite _ _

#print axioms range_ker
#print axioms finite
end HigherReconstruction.PointRecovery.Morita.FiniteCone
end
