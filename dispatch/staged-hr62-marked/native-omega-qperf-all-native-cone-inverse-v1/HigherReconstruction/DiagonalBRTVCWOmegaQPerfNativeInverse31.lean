import HigherReconstruction.DiagonalBRTVCWOmegaQPerfEvalHZero31
import HigherReconstruction.DiagonalBRTVCWNativePerfectFullEpsilon31
import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeTwoSidedHZero31

/-! Beyond the selected residue presentation: the same qPerf inverse
of every actual native perfect-cone arrow evaluates to the original
explicit p ε i in full SY H⁰. The full YY composition or an arbitrary
original-S projection is not used in this recognition proof. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
open CategoryTheory BoundedCoh
open DiagonalTower (Chain)
open DiagonalClasses (H cls onH)
open BoundedSingularHom (cochain CW73FirstDerivedHomInvariant31
  nativePerfect_full_epsilon31 nativePerfect_full_epsilon_d31)
open OmegaNativeConeInverse31 (coneMarkedArrowChain31 coneSY_pεi_cycle31 coneSY_same_inverse_HZero31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

private theorem native_module_left_read_core31 {X Y : Type u}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (f : X →ₗ[k] Y) (g : Y →ₗ[k] X) (h : g.comp f = LinearMap.id)
    (x : X) (z : Y) (hz : f.toFun x = z) :
    g.toFun z = x :=
  (congrArg g.toFun hz.symm).trans (LinearMap.congr_fun h x)

theorem nativeSYQEval_inverse_of_pre31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (e : nativeSYQObj31 A ≅ nativeSYQObj31 B) (f : A ⟶ B)
    (he : e.hom = (qPerf31 R).map ((qAc R).map f))
    (β : H (cochain k B A) 0)
    (hβ : (onH (preFullChain k (A:=A) (B:=B) (C:=A) f) 0).toFun β =
      nativeSYThetaHZero31 k (𝟙 A)) :
    nativeSYQEvalHZero31 k (A:=B) (T:=A) hCW e.inv = β := by
  let U : ModuleCat.{u} k := ModuleCat.of k (H (cochain k B A) 0)
  let V : ModuleCat.{u} k := ModuleCat.of k (H (cochain k A A) 0)
  let α : U ⟶ V := nativeSYQPrecoh31 k A (-1) hCW (A:=A) (B:=B) e.hom
  let γ : V ⟶ U := nativeSYQPrecoh31 k A (-1) hCW (A:=B) (B:=A) e.inv
  have hcomp : α ≫ γ = 𝟙 U := by
    have h := (nativeSYQPrecoh_comp31 k A (-1) hCW (A:=B) (B:=A) (C:=B) e.inv e.hom).symm
    rw [e.inv_hom_id,nativeSYQPrecoh_id31] at h
    exact h
  have hc : γ.hom.comp α.hom = LinearMap.id :=
    congrArg (fun z : U ⟶ U => z.hom) hcomp
  have hh : α.hom = onH (preFullChain k (A:=A) (B:=B) (C:=A) f) 0 := by
    have hmap : α = ModuleCat.ofHom (onH (preFullChain k (A:=A) (B:=B) (C:=A) f) 0) := by
      change nativeSYQPrecoh31 k A (-1) hCW (A:=A) (B:=B) e.hom = _
      rw [he]
      exact nativeSYQPrecoh_map31 k A (-1) hCW f
    exact congrArg (fun z : U ⟶ V => z.hom) hmap
  have hApply : α.hom.toFun β = nativeSYThetaHZero31 k (𝟙 A) :=
    (LinearMap.congr_fun hh β).trans hβ
  exact native_module_left_read_core31 k
    (X:=H (cochain k B A) 0) (Y:=H (cochain k A A) 0)
    α.hom γ.hom hc β (nativeSYThetaHZero31 k (𝟙 A)) hApply

def nativePerfectCommonQIso31 (f : A ⟶ B)
    (hK : nativePerfectK31 R (chainCone31 f)) :
    nativeSYQObj31 A ≅ nativeSYQObj31 B := by
  letI : IsIso ((qPerf31 R).map ((qAc R).map f)) := qPerf31_inverts_native f hK
  exact asIso ((qPerf31 R).map ((qAc R).map f))

def nativePerfectSYInvClass31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (f : A ⟶ B) (hK : nativePerfectK31 R (chainCone31 f)) :
    H (cochain k B A) 0 :=
  let a := ofChain (A:=A) (B:=B) f
  let K := chainCone31 f
  cls (cochain k B A) 0
    (coneSY_pεi_cycle31 k a.val a.property
      (nativePerfect_full_epsilon31 k R hCW K hK)
      (nativePerfect_full_epsilon_d31 k R hCW K hK))

theorem nativePerfectSYInvClass_pre31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (f : A ⟶ B) (hK : nativePerfectK31 R (chainCone31 f)) :
    (onH (preFullChain k (A:=A) (B:=B) (C:=A) f) 0).toFun (nativePerfectSYInvClass31 k hCW f hK) =
      nativeSYThetaHZero31 k (𝟙 A) := by
  let a := ofChain (A:=A) (B:=B) f
  let K := chainCone31 f
  have ha : coneMarkedArrowChain31 a.val a.property = (show Chain A.cochain B.cochain from f) := by
    cases f
    rfl
  have h := (coneSY_same_inverse_HZero31 k a.val a.property
    (nativePerfect_full_epsilon31 k R hCW K hK)
    (nativePerfect_full_epsilon_d31 k R hCW K hK)).1
  rw [ha] at h
  exact h

theorem nativeSYQEval_nativePerfect_inverse31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (f : A ⟶ B) (hK : nativePerfectK31 R (chainCone31 f)) :
    nativeSYQEvalHZero31 k (A:=B) (T:=A) hCW (nativePerfectCommonQIso31 f hK).inv =
      nativePerfectSYInvClass31 k hCW f hK :=
  nativeSYQEval_inverse_of_pre31 k hCW (nativePerfectCommonQIso31 f hK) f rfl
    (nativePerfectSYInvClass31 k hCW f hK) (nativePerfectSYInvClass_pre31 k hCW f hK)

#print axioms nativeSYQEval_inverse_of_pre31
#print axioms nativePerfectCommonQIso31
#print axioms nativePerfectSYInvClass31
#print axioms nativePerfectSYInvClass_pre31
#print axioms nativeSYQEval_nativePerfect_inverse31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
end
