import HigherReconstruction.DiagonalBRTVParity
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



namespace Z2
open DiagonalRect LaurentEvaluateOne
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} {r m : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

theorem entry (x : Ar U V n) (ij : Slot U.frame.w V.frame.w n) :
    matrix x ij.val.1 ij.val.2 = homCoordinates U.frame V.frame n x ij := by
  rw [value,(mono x ij.val.1 ij.val.2).pack,evalOne_single]
  rfl

theorem injective : Function.Injective (matrix (U:=U) (V:=V) (n:=n)) := by
  intro x y h
  apply (homCoordinates U.frame V.frame n).injective
  funext ij
  rw [← entry,← entry,h]

def read (U V : Probe A p) (n : ℤ) :
    Ar U V n →ₗ[A] (shape U).entries (shape V) A n where
  toFun x := ⟨matrix x,grade x⟩
  map_add' x y := by
    apply Subtype.ext
    ext a b
    change matrix (x+y) a b = matrix x a b + matrix y a b
    rw [value,Submodule.coe_add,LinearMap.add_apply,map_add,Finsupp.add_apply,map_add,value,value]
  map_smul' c x := by
    apply Subtype.ext
    ext a b
    change matrix (c • x) a b = c • matrix x a b
    rw [value,value,Submodule.coe_smul_of_tower,LinearMap.smul_apply,
      ← IsScalarTower.algebraMap_smul (Periodic A) c,map_smul,Finsupp.smul_apply,smul_eq_mul,
      map_mul,AlgHom.commutes,Algebra.smul_def]

theorem onto (U V : Probe A p) (n : ℤ) : Function.Surjective (read U V n) := by
  intro m
  obtain ⟨x,h⟩ := (homCoordinates U.frame V.frame n).surjective
    (fun q => m.val q.val.1 q.val.2)
  refine ⟨x,Subtype.ext ?_⟩
  ext a b
  change matrix x a b = m.val a b
  by_cases q : 2*((n+V.frame.w a-U.frame.w b)/2) = n+V.frame.w a-U.frame.w b
  · let z : Slot U.frame.w V.frame.w n := ⟨(a,b),q⟩
    exact (entry x z).trans (congrFun h z)
  · exact (grade x a b q).trans (m.property a b q).symm

/-- Integral degree n in the unfurled dg category is exactly the
n mod 2 ordinary matrices, with no completion in the u direction. -/
def equiv (U V : Probe A p) (n : ℤ) :
    Ar U V n ≃ₗ[A] (shape U).entries (shape V) A n :=
  LinearEquiv.ofBijective (read U V n) ⟨fun _ _ e => injective (congrArg Subtype.val e),
    onto U V n⟩

#print axioms entry
#print axioms injective
#print axioms equiv

end Z2
end HigherReconstruction.PointRecovery.Morita
end
