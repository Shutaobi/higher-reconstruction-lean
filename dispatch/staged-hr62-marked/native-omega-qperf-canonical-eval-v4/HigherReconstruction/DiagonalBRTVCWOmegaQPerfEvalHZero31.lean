import HigherReconstruction.DiagonalBRTVCWOmegaQPerfHZeroLinear31

/-! All actual qPerf arrows evaluate on the literal full SY H⁰ unit.
Every ordinary underlying native chain arrow reads as Θ of the same
arrow. The native H⁰ action is typed first, separately from
evaluation on a single class. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
open CategoryTheory BoundedCoh
open DiagonalTower (Chain)
open DiagonalClasses (H cls onH)
open BoundedSingularHom (cochain thetaCycle firstIota_thetaClass CW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B T : BoundedCoh R}

def nativeSYThetaHZero31 (f : A ⟶ B) : H (cochain k A B) 0 :=
  cls (cochain k A B) 0 (thetaCycle k (A:=A) (B:=B) f)

def nativeSYQEvalHZero31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (f : nativeSYQObj31 A ⟶ nativeSYQObj31 T) : H (cochain k A T) 0 :=
  (nativeSYQPreHZeroLinear31 k T hCW (A:=A) (B:=T) f).toFun
    (nativeSYThetaHZero31 k (𝟙 T))

private theorem nativeSY_eval_comp_core31 {X Y Z : Type u}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z) (w : X →ₗ[k] Z) (e : w = g.comp f) (x : X) :
    w.toFun x = g.toFun (f.toFun x) :=
  congrArg (fun m : X →ₗ[k] Z => m.toFun x) e

theorem nativeSYQEvalHZero_comp31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (f : nativeSYQObj31 A ⟶ nativeSYQObj31 B) (g : nativeSYQObj31 B ⟶ nativeSYQObj31 T) :
    @Eq (H (cochain k A T) 0)
      (nativeSYQEvalHZero31 k (A:=A) (T:=T) hCW (f ≫ g))
      ((nativeSYQPreHZeroLinear31 k T hCW (A:=A) (B:=B) f).toFun
        (nativeSYQEvalHZero31 k (A:=B) (T:=T) hCW g)) :=
  nativeSY_eval_comp_core31 k
    (X:=H (cochain k T T) 0) (Y:=H (cochain k B T) 0) (Z:=H (cochain k A T) 0)
    (nativeSYQPreHZeroLinear31 k T hCW (A:=B) (B:=T) g)
    (nativeSYQPreHZeroLinear31 k T hCW (A:=A) (B:=B) f)
    (nativeSYQPreHZeroLinear31 k T hCW (A:=A) (B:=T) (f ≫ g))
    (nativeSYQPreHZeroLinear_comp31 k T hCW (A:=A) (B:=B) (C:=T) f g)
    (nativeSYThetaHZero31 k (𝟙 T))

theorem nativeSYQEvalHZero_id31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    nativeSYQEvalHZero31 k (A:=T) (T:=T) hCW (𝟙 (nativeSYQObj31 T)) =
      nativeSYThetaHZero31 k (𝟙 T) :=
  LinearMap.congr_fun (nativeSYQPreHZeroLinear_id31 k T hCW (A:=T))
    (nativeSYThetaHZero31 k (𝟙 T))

theorem nativeSYQEvalHZero_map31 (hCW : CW73FirstDerivedHomInvariant31 k R) (f : A ⟶ T) :
    nativeSYQEvalHZero31 k (A:=A) (T:=T) hCW ((qPerf31 R).map ((qAc R).map f)) =
      nativeSYThetaHZero31 k f := by
  have hm := LinearMap.congr_fun (nativeSYQPreHZeroLinear_map31 k T hCW f)
    (nativeSYThetaHZero31 k (𝟙 T))
  have e : Chain.comp (Chain.id T.cochain) f = (show Chain A.cochain T.cochain from f) :=
    CategoryTheory.Category.comp_id f
  have ht := pre_singular_theta k (A:=A) (B:=T) (C:=T) f (Chain.id T.cochain)
  rw [e] at ht
  exact hm.trans (by simpa only [firstIota_thetaClass,nativeSYThetaHZero31] using ht)

#print axioms nativeSYQEvalHZero31
#print axioms nativeSYQEvalHZero_comp31
#print axioms nativeSYQEvalHZero_id31
#print axioms nativeSYQEvalHZero_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
end
