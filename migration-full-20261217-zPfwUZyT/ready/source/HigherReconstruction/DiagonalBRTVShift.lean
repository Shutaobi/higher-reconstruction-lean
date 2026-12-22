import HigherReconstruction.DiagonalBRTVGraded
import HigherReconstruction.DiagonalEnhancementFramed
import HigherReconstruction.DiagonalSupportThick
import HigherReconstruction.HHBarCharUpperEquiv
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


namespace Slice
variable {A : Type v} [CommRing A] (p : Periodic A)
    (φ : k →+* A) {U V : Probe A p}

/-- All finite free factorizations, with a homogeneous basis, without
a support condition. Restriction of scalars is only along k → A. -/
def factors : Category.{u,v,v+1} k := ⟨Probe A p,model φ id⟩

variable {p}

def inShift (V : Probe A p) (n : ℤ) : Ar (V.shift n) V n :=
  ⟨LinearMap.id,fun _ _ h => h⟩

def outShift (V : Probe A p) (n : ℤ) : Ar V (V.shift n) (-n) :=
  ⟨LinearMap.id,by
    intro m x h
    change x ∈ V.obj.part (m + -n + n)
    rw [add_assoc,neg_add_cancel,add_zero]
    exact h⟩

theorem inShift_d (V : Probe A p) (n : ℤ) :
    (H (V.shift n) V).d n (inShift V n) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [hom_apply]
  change V.obj.D v - twist n ((twist n V.obj.D) v) = 0
  rw [DiagonalDual.twist_apply]
  unfold twist
  split <;> simp

theorem outShift_d (V : Probe A p) (n : ℤ) :
    (H V (V.shift n)).d (-n) (outShift V n) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [hom_apply]
  change (twist n V.obj.D) v - twist (-n) (V.obj.D v) = 0
  rw [DiagonalDual.twist_apply]
  unfold twist
  split <;> split <;> first | omega | simp

theorem shift_gr (V : Probe A p) (n : ℤ) :
    (factors p φ).dg.GrSplit (V.shift n) V n := by
  let L := (factors p φ).dg
  let x : L.ZMap (V.shift n) V n := ⟨inShift V n,inShift_d V n⟩
  let y : L.ZMap V (V.shift n) (-n) := ⟨outShift V n,outShift_d V n⟩
  refine ⟨cls (L.hom _ _) _ x,cls (L.hom _ _) _ y,?_⟩
  rw [Table.comp_cls]
  rfl

theorem gr_shift (h : (factors p φ).dg.GrSplit U V n) :
    (pair φ U (V.shift n)).Split false true := by
  obtain ⟨x,y,e⟩ := h
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  rw [Table.comp_cls] at e
  let L := pair φ U (V.shift n)
  let a : L.ZMap false true 0 := ⟨toward (U:=U) (V:=V) x.val,toward_d _ x.property⟩
  let b : L.ZMap true false 0 := ⟨away (U:=U) (V:=V) (add_neg_cancel n) y.val,
    away_d _ _ y.property⟩
  refine ⟨cls (L.hom _ _) _ a,cls (L.hom _ _) _ b,?_⟩
  rw [Table.comp_cls]
  exact e

theorem thick_of_gr {K : Probe A p} (h : (factors p φ).dg.GrSplit U V n)
    (t : Cones.Thick φ K V) : Cones.Thick φ K U :=
  .summand (gr_shift φ h) (.shift _ t)

#print axioms shift_gr
#print axioms gr_shift
#print axioms thick_of_gr
end Slice
end HigherReconstruction.PointRecovery.Morita
end
