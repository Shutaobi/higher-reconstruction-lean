import HigherReconstruction.DiagonalBRTVCWOmegaQPerfDisplayedAction31

/-! Explicit transport from the existing indexed degree (-1)+1 of
the full qPerf action to the literal cochain degree 0. It is the
integer equality alone and not a chosen identification of any two
cohomology groups. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
open CategoryTheory BoundedCoh
open DiagonalTower (Cochain Chain)
open DiagonalClasses (H onH)
open BoundedSingularHom (cochain CW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

private theorem nativeSY_int_zero31 : (-1 : ℤ)+1 = 0 := by decide

private def nativeSYDegreeLinearCast31 (X Y : Cochain.{u,u} k) {m n : ℤ} (e : m = n)
    (f : H X m →ₗ[k] H Y m) : H X n →ₗ[k] H Y n :=
  cast (congrArg (fun z : ℤ => H X z →ₗ[k] H Y z) e) f

private theorem nativeSYDegreeLinearCast_id31 (X : Cochain.{u,u} k) {m n : ℤ} (e : m = n) :
    nativeSYDegreeLinearCast31 k X X e LinearMap.id = LinearMap.id := by
  cases e
  rfl

private theorem nativeSYDegreeLinearCast_comp31 (X Y Z : Cochain.{u,u} k) {m n : ℤ} (e : m = n)
    (f : H X m →ₗ[k] H Y m) (g : H Y m →ₗ[k] H Z m) :
    nativeSYDegreeLinearCast31 k X Z e (g.comp f) =
      (nativeSYDegreeLinearCast31 k Y Z e g).comp (nativeSYDegreeLinearCast31 k X Y e f) := by
  cases e
  rfl

private theorem nativeSYDegreeLinearCast_onH31 {X Y : Cochain.{u,u} k} {m n : ℤ} (e : m = n)
    (f : Chain X Y) :
    nativeSYDegreeLinearCast31 k X Y e (onH f m) = onH f n := by
  cases e
  rfl

variable (T : BoundedCoh R) (hCW : CW73FirstDerivedHomInvariant31 k R)
variable {A B C : BoundedCoh R}

def nativeSYQPreHZeroLinear31 (f : nativeSYQObj31 A ⟶ nativeSYQObj31 B) :
    H (cochain k B T) 0 →ₗ[k] H (cochain k A T) 0 :=
  nativeSYDegreeLinearCast31 k (cochain k B T) (cochain k A T) nativeSY_int_zero31
    (nativeSYQPrecoh31 k T (-1) hCW (A:=A) (B:=B) f).hom

theorem nativeSYQPreHZeroLinear_id31 :
    nativeSYQPreHZeroLinear31 k T hCW (A:=A) (B:=A) (𝟙 (nativeSYQObj31 A)) = LinearMap.id := by
  unfold nativeSYQPreHZeroLinear31
  rw [nativeSYQPrecoh_id31,ModuleCat.hom_id] <;>
    exact nativeSYDegreeLinearCast_id31 k (cochain k A T) nativeSY_int_zero31

theorem nativeSYQPreHZeroLinear_comp31 (f : nativeSYQObj31 A ⟶ nativeSYQObj31 B)
    (g : nativeSYQObj31 B ⟶ nativeSYQObj31 C) :
    nativeSYQPreHZeroLinear31 k T hCW (A:=A) (B:=C) (f ≫ g) =
      (nativeSYQPreHZeroLinear31 k T hCW (A:=A) (B:=B) f).comp
        (nativeSYQPreHZeroLinear31 k T hCW (A:=B) (B:=C) g) := by
  unfold nativeSYQPreHZeroLinear31
  rw [nativeSYQPrecoh_comp31,ModuleCat.hom_comp] <;>
    exact nativeSYDegreeLinearCast_comp31 k (cochain k C T) (cochain k B T) (cochain k A T)
      nativeSY_int_zero31 _ _

theorem nativeSYQPreHZeroLinear_map31 (f : A ⟶ B) :
    nativeSYQPreHZeroLinear31 k T hCW (A:=A) (B:=B) ((qPerf31 R).map ((qAc R).map f)) =
      onH (preFullChain k (A:=A) (B:=B) (C:=T) f) 0 := by
  unfold nativeSYQPreHZeroLinear31
  rw [nativeSYQPrecoh_map31,ModuleCat.hom_ofHom] <;>
    exact nativeSYDegreeLinearCast_onH31 k nativeSY_int_zero31 (preFullChain k (A:=A) (B:=B) (C:=T) f)

#print axioms nativeSYQPreHZeroLinear31
#print axioms nativeSYQPreHZeroLinear_id31
#print axioms nativeSYQPreHZeroLinear_comp31
#print axioms nativeSYQPreHZeroLinear_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
end
