import HigherReconstruction.DiagonalBRTVCWNativePerfectFullVanishing31
import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeRightHZero31

/-! Independence of the chosen genuine ε in the original native perfect
cone: their difference is a boundary in the actual full Ω colimit;
literal pre i and odd post p send it to an explicit boundary, with
the original sign. The resulting H⁰ marked inverse class is canonical
within this model, without any assumption on an external projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain)
open DiagonalClasses (cls cls_eq)
open DiagonalEnriched (boundary_at boundaries)
open BoundedCoh (Homogeneous delta nativePerfectK31)
open BoundedCoh.NativeCone31 (cone)
open BoundedSingularHom (cochain Limit differential thetaCycle CW73FirstDerivedHomInvariant31
  nativePerfect_full_cycle_boundary31)
open BoundedSingularPre (preFullChain)
open OmegaTargetShift31 (postOrdinaryPlusOne31 postOrdinaryPlusOne_d31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem coneSY_pεi_independent_boundary31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (f : Homogeneous A B 0) (hf : delta 0 f = 0) (hK : nativePerfectK31 R (cone f hf))
    (ε δ : Limit k (cone f hf) (cone f hf) (-1))
    (hε : differential k (cone f hf) (cone f hf) (-1) ε =
      (thetaCycle k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)).val)
    (hδ : differential k (cone f hf) (cone f hf) (-1) δ =
      (thetaCycle k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)).val) :
    ∃ w : Limit k B A (-1), differential k B A (-1) w =
      coneSY_pεi31 k f hf ε - coneSY_pεi31 k f hf δ := by
  let K := cone f hf
  let x : Limit k K K ((-2 : ℤ)+1) := ε - δ
  have hx : differential k K K ((-2 : ℤ)+1) x = 0 := by
    change differential k K K (-1) (ε - δ) = 0
    rw [map_sub,hε,hδ,sub_self]
  obtain ⟨b,hb⟩ := nativePerfect_full_cycle_boundary31 k R K K hCW hK (-2) x hx
  let P := preFullChain k (A:=B) (B:=K) (C:=K) (coneTargetInChain31 f hf)
  let p := coneSourceOutChain31 f hf
  let u := postOrdinaryPlusOne31 k (A:=B) (B:=K) (C:=A) p (-2) (P.app (-2) b)
  have hP : differential k B K (-2) (P.app (-2) b) = P.app (-1) (differential k K K (-2) b) :=
    P.comm (-2) b
  refine ⟨-u,?_⟩
  rw [map_neg]
  change -(differential k B A ((-2 : ℤ)+1)
    (postOrdinaryPlusOne31 k (A:=B) (B:=K) (C:=A) p (-2) (P.app (-2) b))) = _
  rw [postOrdinaryPlusOne_d31,neg_neg]
  change postOrdinaryPlusOne31 k (A:=B) (B:=K) (C:=A) p (-1)
    (differential k B K (-2) (P.app (-2) b)) = _
  rw [hP,hb]
  change postOrdinaryPlusOne31 k (A:=B) (B:=K) (C:=A) p (-1) (P.app (-1) (ε - δ)) = _
  rw [map_sub,map_sub]
  rfl

theorem coneSY_pεi_independent_HZero31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (f : Homogeneous A B 0) (hf : delta 0 f = 0) (hK : nativePerfectK31 R (cone f hf))
    (ε δ : Limit k (cone f hf) (cone f hf) (-1))
    (hε : differential k (cone f hf) (cone f hf) (-1) ε =
      (thetaCycle k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)).val)
    (hδ : differential k (cone f hf) (cone f hf) (-1) δ =
      (thetaCycle k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)).val) :
    cls (cochain k B A) 0 (coneSY_pεi_cycle31 k f hf ε hε) =
      cls (cochain k B A) 0 (coneSY_pεi_cycle31 k f hf δ hδ) := by
  apply (cls_eq _ _).2
  let D := cochain k B A
  let e : Limit k B A ((-1 : ℤ)+1) := coneSY_pεi31 k f hf ε
  let d : Limit k B A ((-1 : ℤ)+1) := coneSY_pεi31 k f hf δ
  let x : Limit k B A ((-1 : ℤ)+1) := e-d
  change x ∈ boundaries D ((-1 : ℤ)+1)
  obtain ⟨w,hw⟩ := coneSY_pεi_independent_boundary31 k hCW f hf hK ε δ hε hδ
  exact (boundary_at (D:=D) (n:=-1) x).2 ⟨w,hw⟩

#print axioms coneSY_pεi_independent_boundary31
#print axioms coneSY_pεi_independent_HZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
