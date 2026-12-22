import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeLeftBoundary31
import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeRightHZero31

/-! Both action equations for the same actual cone inverse on the
original full SY H⁰, with the left action justified by p ε J.
This does not identify that class with one from another model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain)
open DiagonalClasses (H cls cls_eq onH onH_cls)
open DiagonalEnriched (boundary_at boundaries)
open BoundedCoh (Homogeneous delta)
open BoundedCoh.NativeCone31 (cone)
open BoundedSingularHom (cochain Limit differential thetaCycle)
open BoundedSingularPre (preFullChain preLimit)
open BoundedSingularPostStage (postFullChain31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem coneSY_pεi_left_HZero31 (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (ε : Limit k (cone f hf) (cone f hf) (-1))
    (hε : differential k (cone f hf) (cone f hf) (-1) ε =
      (thetaCycle k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)).val) :
    onH (preFullChain k (A:=A) (B:=B) (C:=A) (coneMarkedArrowChain31 f hf)) 0
        (cls (cochain k B A) 0 (coneSY_pεi_cycle31 k f hf ε hε)) =
      cls (cochain k A A) 0 (thetaCycle k (A:=A) (B:=A) (Chain.id A.cochain)) := by
  rw [onH_cls]
  apply (cls_eq _ _).2
  let D := cochain k A A
  let preP : Limit k A A ((-1 : ℤ)+1) :=
    preLimit k (A:=A) (B:=B) (C:=A) (coneMarkedArrowChain31 f hf) 0 (coneSY_pεi31 k f hf ε)
  let idA : Limit k A A ((-1 : ℤ)+1) := (thetaCycle k (A:=A) (B:=A) (Chain.id A.cochain)).val
  let a : Limit k A A ((-1 : ℤ)+1) := preP - idA
  change a ∈ boundaries D ((-1 : ℤ)+1)
  obtain ⟨w,hw⟩ := coneSY_pεi_left_boundary31 k f hf ε hε
  exact (boundary_at (D:=D) (n:=-1) a).2 ⟨w,hw⟩

theorem coneSY_same_inverse_HZero31 (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (ε : Limit k (cone f hf) (cone f hf) (-1))
    (hε : differential k (cone f hf) (cone f hf) (-1) ε =
      (thetaCycle k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)).val) :
    let a := cls (cochain k B A) 0 (coneSY_pεi_cycle31 k f hf ε hε)
    onH (preFullChain k (A:=A) (B:=B) (C:=A) (coneMarkedArrowChain31 f hf)) 0 a =
        cls (cochain k A A) 0 (thetaCycle k (A:=A) (B:=A) (Chain.id A.cochain)) ∧
      onH (postFullChain31 k (A:=B) (B:=A) (C:=B) (coneMarkedArrowChain31 f hf)) 0 a =
        cls (cochain k B B) 0 (thetaCycle k (A:=B) (B:=B) (Chain.id B.cochain)) :=
  ⟨coneSY_pεi_left_HZero31 k f hf ε hε, coneSY_pεi_right_HZero31 k f hf ε hε⟩

#print axioms coneSY_pεi_left_HZero31
#print axioms coneSY_same_inverse_HZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
