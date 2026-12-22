import HigherReconstruction.DiagonalBRTVCWBoundedInternalSquare
import HigherReconstruction.DiagonalBRTVCWBoundedMixedSquare
import HigherReconstruction.DiagonalBRTVCWBoundedExteriorSquare

/-! The actual full Yoneda Hom complex of native bounded coherent
complexes, using all arities in every degree. At this point no product
or comparison to the second quotient is asserted. The chain Theta is
a genuine degree-zero cycle in this untruncated first complex. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedFirstY
open DiagonalTower (Cochain Chain)
open DiagonalClasses (cycles H cls)
open BoundedTheta (Carrier thetaChain)
open BoundedInternal (internal thetaChain_internal_zero)
open BoundedExterior (exterior thetaChain_exterior_zero)
open BoundedInternalSquare (internal_square)
open BoundedExteriorSquare (exterior_square)
open BoundedMixedSquare (mixed_square)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

def differential (q : ℤ) : Carrier k A B q →ₗ[k] Carrier k A B (q+1) :=
  BoundedInternal.differential k q + BoundedExterior.differential k q

theorem differential_square (q : ℤ) (a : Carrier k A B q) :
    differential k (A:=A) (B:=B) (q+1) (differential k (A:=A) (B:=B) q a) = 0 := by
  simp only [differential, LinearMap.add_apply, map_add]
  change BoundedInternal.internal k (A:=A) (B:=B) (q+1) (BoundedInternal.internal k q a) +
      BoundedExterior.exterior k (A:=A) (B:=B) (q+1) (BoundedInternal.internal k q a) +
      (BoundedInternal.internal k (A:=A) (B:=B) (q+1) (BoundedExterior.exterior k q a) +
        BoundedExterior.exterior k (A:=A) (B:=B) (q+1) (BoundedExterior.exterior k q a)) = 0
  simpa only [internal_square, exterior_square, zero_add, add_zero] using mixed_square k q a

def cochain (A B : BoundedCoh R) : Cochain.{u,u} k where
  X := Carrier k A B
  d := differential k
  dd := differential_square k

def thetaCycle (f : Chain A.cochain B.cochain) : cycles (cochain k A B) 0 :=
  ⟨thetaChain k (A:=A) (B:=B) f, LinearMap.mem_ker.mpr (by
    change BoundedInternal.internal k (A:=A) (B:=B) 0 (thetaChain k (A:=A) (B:=B) f) +
      BoundedExterior.exterior k (A:=A) (B:=B) 0 (thetaChain k (A:=A) (B:=B) f) = 0
    rw [thetaChain_internal_zero, thetaChain_exterior_zero]
    exact add_zero (0 : Carrier k A B (0+1)))⟩

theorem thetaCycle_val (f : Chain A.cochain B.cochain) :
    (thetaCycle k (A:=A) (B:=B) f).val = thetaChain k (A:=A) (B:=B) f := rfl

/-- The class of this particular Theta arrow in genuine all-arity
first Yoneda cohomology, without projecting to a singular window. -/
def thetaClass (f : Chain A.cochain B.cochain) : H (cochain k A B) 0 :=
  cls (cochain k A B) 0 (thetaCycle k (A:=A) (B:=B) f)

#print axioms differential_square
#print axioms thetaCycle
#print axioms thetaCycle_val
#print axioms thetaClass
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedFirstY
end
