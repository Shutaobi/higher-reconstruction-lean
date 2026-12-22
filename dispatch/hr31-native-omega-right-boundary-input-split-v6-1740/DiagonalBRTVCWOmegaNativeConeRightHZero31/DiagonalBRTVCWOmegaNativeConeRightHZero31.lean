import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeRightBoundary31

/-! The intrinsically computed right inverse as an equality in H⁰ of the
literal full singular Yoneda Hom. This is only ordinary postcomposition
with f, not a blanket assertion of compatibility of two dg models. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain)
open DiagonalClasses (H cycles cls cls_eq onH onH_cls)
open DiagonalEnriched (boundary_at boundaries)
open BoundedCoh (Homogeneous delta)
open BoundedCoh.NativeCone31 (cone)
open BoundedSingularHom (cochain Limit differential thetaCycle)
open BoundedSingularPostStage (postFullChain31 postLimit31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

def coneSY_pεi_cycle31 (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (ε : Limit k (cone f hf) (cone f hf) (-1))
    (hε : differential k (cone f hf) (cone f hf) (-1) ε =
      (thetaCycle k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)).val) :
    cycles (cochain k B A) 0 :=
  ⟨coneSY_pεi31 k f hf ε, coneSY_pεi_closed31 k f hf ε hε⟩

theorem coneSY_pεi_right_HZero31 (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (ε : Limit k (cone f hf) (cone f hf) (-1))
    (hε : differential k (cone f hf) (cone f hf) (-1) ε =
      (thetaCycle k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)).val) :
    onH (postFullChain31 k (A:=B) (B:=A) (C:=B) (coneMarkedArrowChain31 f hf)) 0
        (cls (cochain k B A) 0 (coneSY_pεi_cycle31 k f hf ε hε)) =
      cls (cochain k B B) 0 (thetaCycle k (A:=B) (B:=B) (Chain.id B.cochain)) := by
  rw [onH_cls]
  apply (cls_eq _ _).2
  let D := cochain k B B
  let postP : Limit k B B ((-1 : ℤ)+1) :=
    postLimit31 k (A:=B) (B:=A) (C:=B) (coneMarkedArrowChain31 f hf) 0 (coneSY_pεi31 k f hf ε)
  let idB : Limit k B B ((-1 : ℤ)+1) := (thetaCycle k (A:=B) (B:=B) (Chain.id B.cochain)).val
  let b : Limit k B B ((-1 : ℤ)+1) := postP - idB
  change b ∈ boundaries D ((-1 : ℤ)+1)
  obtain ⟨w,hw⟩ := coneSY_pεi_right_boundary31 k f hf ε hε
  exact (boundary_at (D:=D) (n:=-1) b).2 ⟨w,hw⟩

#print axioms coneSY_pεi_cycle31
#print axioms coneSY_pεi_right_HZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
