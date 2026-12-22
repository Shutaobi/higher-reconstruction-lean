import HigherReconstruction.DiagonalBRTVCWOmegaQPerfDisplayedAction31

/-! Evaluate an arbitrary actual qPerf arrow on the actual full SY
unit at its target. The construction reads every original ordinary
native chain arrow as Θ of that same arrow. It does not claim this
map is a bijection or a comparison to an arbitrary marked S. -/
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
  (nativeSYQPrecoh31 k T (-1) hCW (A:=A) (B:=T) f).hom.toFun (nativeSYThetaHZero31 k (𝟙 T))

theorem nativeSYQEvalHZero_comp31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (f : nativeSYQObj31 A ⟶ nativeSYQObj31 B) (g : nativeSYQObj31 B ⟶ nativeSYQObj31 T) :
    nativeSYQEvalHZero31 k (A:=A) (T:=T) hCW (f ≫ g) =
      (nativeSYQPrecoh31 k T (-1) hCW (A:=A) (B:=B) f).hom.toFun
        (nativeSYQEvalHZero31 k (A:=B) (T:=T) hCW g) :=
  congrArg (fun z : ModuleCat.of k (H (cochain k T T) 0) ⟶
    ModuleCat.of k (H (cochain k A T) 0) => z.hom.toFun (nativeSYThetaHZero31 k (𝟙 T)))
    (nativeSYQPrecoh_comp31 k T (-1) hCW (A:=A) (B:=B) (C:=T) f g)

theorem nativeSYQEvalHZero_id31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    nativeSYQEvalHZero31 k (A:=T) (T:=T) hCW (𝟙 (nativeSYQObj31 T)) =
      nativeSYThetaHZero31 k (𝟙 T) :=
  congrArg (fun z : ModuleCat.of k (H (cochain k T T) 0) ⟶
    ModuleCat.of k (H (cochain k T T) 0) => z.hom.toFun (nativeSYThetaHZero31 k (𝟙 T)))
    (nativeSYQPrecoh_id31 k T (-1) hCW (A:=T))

theorem nativeSYQEvalHZero_map31 (hCW : CW73FirstDerivedHomInvariant31 k R) (f : A ⟶ T) :
    nativeSYQEvalHZero31 k (A:=A) (T:=T) hCW ((qPerf31 R).map ((qAc R).map f)) =
      nativeSYThetaHZero31 k f := by
  let unit := nativeSYThetaHZero31 k (𝟙 T)
  have hm := congrArg (fun z : ModuleCat.of k (H (cochain k T T) 0) ⟶
    ModuleCat.of k (H (cochain k A T) 0) => z.hom.toFun unit)
    (nativeSYQPrecoh_map31 k T (-1) hCW f)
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
