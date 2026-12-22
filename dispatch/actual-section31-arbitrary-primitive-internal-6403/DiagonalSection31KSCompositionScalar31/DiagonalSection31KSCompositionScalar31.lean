import HigherReconstruction.DiagonalKSAdditive

/-! The two original graded class compositions are linear in each
variable over the very coefficient ring of the original probes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.KS
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts)

universe u
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W : Probe A p} {i j n : ℤ}

theorem comp_smul_right31 (e : i+j=n) (r : A) (x : Hom V W i) (y : Hom U V j) :
    comp e x (r • y) = r • comp e x y := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  rw [← map_smul,comp_cls,comp_cls,← map_smul]
  exact congrArg (cls (H U W) n) (Subtype.ext (map_smul (op e x.val) r y.val))

theorem comp_smul_left31 (e : i+j=n) (r : A) (x : Hom V W i) (y : Hom U V j) :
    comp e (r • x) y = r • comp e x y := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  rw [← map_smul,comp_cls,comp_cls,← map_smul]
  exact congrArg (cls (H U W) n) (Subtype.ext
    (DFunLike.congr_fun (map_smul (op e) r x.val) y.val))

#print axioms comp_smul_right31
#print axioms comp_smul_left31
end HigherReconstruction.PointRecovery.KS
end
