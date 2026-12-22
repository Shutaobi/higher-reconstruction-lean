import HigherReconstruction.HHBCKConeIn
import HigherReconstruction.HHBCKSuspension

/-! Homotopy pushouts of arbitrary right fractions are constructed using
two cones. The chosen signs make the homotopy of the square the tautological
inclusion of the original common source. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory BarCoderivation BarDesuspension
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
    {M : Model k A R} {P : DGSide M Q} {X Y Z : Obj P}

theorem shifted_acyclic (n : ℤ) (h : X.dg.Acyclic) : (shifted n X).dg.Acyclic := by
  intro i x hx dx
  change koszulSign k n • X.dg.δ x = 0 at dx
  have d : X.dg.δ x = 0 := by
    simpa only [sign_smul_involutive,smul_zero] using
      congrArg (fun y : X.V => koszulSign k n • y) dx
  obtain ⟨y,hy,ey⟩ := h (i+n) x hx d
  refine ⟨koszulSign k n • y,?_,?_⟩
  · change koszulSign k n • y ∈ X.dg.weight (i-1+n)
    rw [show i-1+n=i+n-1 by omega]
    exact Submodule.smul_mem _ _ hy
  · change koszulSign k n • X.dg.δ (koszulSign k n • y) = x
    rw [map_smul,sign_smul_involutive,ey]

namespace Closed
variable (s : Closed Z X) (f : Closed Z Y)

/-- Cone(s)[−1] → Y, induced by f. -/
def pushMap : Closed (shifted (-1) s.coneObj) Y where
  f := f.f.comp (LinearMap.snd k X.V Z.V)
  graded := by
    constructor
    · intro x q
      exact f.graded.1 x.2 q
    · intro i x hx
      have h : x.2 ∈ Z.dg.weight (i+(-1)+1) := hx.2
      rw [show i+(-1)+1 = i by omega] at h
      exact f.graded.2 i _ h
  chain z := by
    change Y.dg.δ (f.f z.2) = f.f (koszulSign k (-1) • -Z.dg.δ z.2)
    rw [sign_neg_one,neg_one_smul,neg_neg,f.chain]

def pushLeft : Closed X (s.pushMap f).coneObj where
  f := (0 : X.V →ₗ[k] Y.V).prod ((-LinearMap.id : X.V →ₗ[k] X.V).prod (0 : X.V →ₗ[k] Z.V))
  graded := by
    constructor
    · intro x q
      change ((0:Y.V),(-X.dg.action.act q x,(0:Z.V))) =
        (Y.dg.action.act q 0,(X.dg.action.act q (-x),Z.dg.action.act q 0))
      rw [map_zero,map_neg,map_zero]
    · intro i x hx
      rw [add_zero]
      refine ⟨Submodule.zero_mem _,?_,Submodule.zero_mem _⟩
      change -x ∈ X.dg.weight (i+1+(-1))
      rw [show i+1+(-1)=i by omega]
      exact Submodule.neg_mem _ hx
  chain x := by
    change (Y.dg.δ 0 + f.f 0,
      (- (koszulSign k (-1) • (X.dg.δ (-x) + s.f 0)), - (koszulSign k (-1) • -Z.dg.δ 0))) =
      ((0:Y.V),(-X.dg.δ x,(0:Z.V)))
    simp only [map_zero,map_neg,sign_neg_one,neg_one_smul,add_zero,neg_neg,neg_zero]

theorem push_square :
    asClass f ≫ asClass (s.pushMap f).coneIn = asClass s ≫ asClass (s.pushLeft f) := by
  change asClass (f.comp (s.pushMap f).coneIn) = asClass (s.comp (s.pushLeft f))
  apply (class_eq_iff _ _).mpr
  refine ⟨(0 : Z.V →ₗ[k] Y.V).prod ((0 : Z.V →ₗ[k] X.V).prod
    (LinearMap.id : Z.V →ₗ[k] Z.V)),⟨fun z q => ?_,fun i z hz => ?_⟩,fun z => ?_⟩
  · change ((0:Y.V),((0:X.V),Z.dg.action.act q z)) =
      (Y.dg.action.act q 0,(X.dg.action.act q 0,Z.dg.action.act q z))
    rw [map_zero,map_zero]
  · refine ⟨Submodule.zero_mem _,Submodule.zero_mem _,?_⟩
    change z ∈ Z.dg.weight (i+(-1)+1+(-1)+1)
    rw [show i+(-1)+1+(-1)+1=i by omega]
    exact hz
  · change (f.f z - 0,((0:X.V)-(-s.f z),(0:Z.V)-0)) =
      (Y.dg.δ 0 + f.f z + 0,(- (koszulSign k (-1) • (X.dg.δ 0 + s.f z)) + 0,
        - (koszulSign k (-1) • -Z.dg.δ z) + Z.dg.δ z))
    simp only [map_zero,sign_neg_one,neg_one_smul,neg_neg,zero_add,add_zero,
      sub_zero,zero_sub,neg_add_cancel]

theorem push_quasi (hs : quasi P (asClass s)) : quasi P (asClass (s.pushMap f).coneIn) :=
  (s.pushMap f).coneIn_quasi (shifted_acyclic (X:=s.coneObj) (-1) (s.cone_acyclic hs))

#print axioms shifted_acyclic
#print axioms pushMap
#print axioms push_square
#print axioms push_quasi
end Closed
end HigherReconstruction.HHBarMap.LiteralK
end
