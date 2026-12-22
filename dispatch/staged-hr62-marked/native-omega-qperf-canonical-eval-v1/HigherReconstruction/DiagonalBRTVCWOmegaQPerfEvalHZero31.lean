import HigherReconstruction.DiagonalBRTVCWOmegaFixedHomAfterPerf31

/-! The actual full SY target receives a canonical H⁰ evaluation of
each morphism of the existing two-stage ordinary localization. The
map uses the actual fixed-target action on the literal unit; it does
not assert that this evaluation is bijective or that it lands in any
given original marked enhancement. Its readback on every native chain
map is precisely Θ, not a chosen competing normalization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre

open CategoryTheory BoundedCoh
open DiagonalTower (Chain)
open DiagonalClasses (H cls onH)
open BoundedSingularHom (cochain thetaCycle firstIota_thetaClass CW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B T : BoundedCoh R}

abbrev nativeSYQObj31 (X : BoundedCoh R) : SecondDerived31 R :=
  (qPerf31 R).obj ((qAc R).obj X)

def nativeSYThetaHZero31 (f : A ⟶ B) : H (cochain k A B) 0 :=
  cls (cochain k A B) 0 (thetaCycle k (A:=A) (B:=B) f)

def nativeSYQEvalHZero31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (f : nativeSYQObj31 A ⟶ nativeSYQObj31 T) : H (cochain k A T) 0 :=
  ((nativeSYFixedHomH_afterPerf31 k T (-1) hCW).map f).unop (nativeSYThetaHZero31 k (𝟙 T))

theorem nativeSYQEvalHZero_comp31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (f : nativeSYQObj31 A ⟶ nativeSYQObj31 B)
    (g : nativeSYQObj31 B ⟶ nativeSYQObj31 T) :
    nativeSYQEvalHZero31 k (A:=A) (T:=T) hCW (f ≫ g) =
      ((nativeSYFixedHomH_afterPerf31 k T (-1) hCW).map f).unop
        (nativeSYQEvalHZero31 k (A:=B) (T:=T) hCW g) := by
  unfold nativeSYQEvalHZero31
  rw [Functor.map_comp] <;> rfl

theorem nativeSYQEvalHZero_id31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    nativeSYQEvalHZero31 k (A:=T) (T:=T) hCW (𝟙 (nativeSYQObj31 T)) =
      nativeSYThetaHZero31 k (𝟙 T) := by
  unfold nativeSYQEvalHZero31
  rw [Functor.map_id] <;> rfl

theorem nativeSYQEvalHZero_map31 (hCW : CW73FirstDerivedHomInvariant31 k R) (f : A ⟶ T) :
    nativeSYQEvalHZero31 k (A:=A) (T:=T) hCW ((qPerf31 R).map ((qAc R).map f)) =
      nativeSYThetaHZero31 k f := by
  unfold nativeSYQEvalHZero31
  rw [nativeSYFixedHomH_afterPerf_map31 k T (-1) hCW]
  change onH (preFullChain k (A:=A) (B:=T) (C:=T) f) 0
      (nativeSYThetaHZero31 k (𝟙 T)) = nativeSYThetaHZero31 k f
  have e : Chain.comp (Chain.id T.cochain) f = (show Chain A.cochain T.cochain from f) :=
    CategoryTheory.Category.comp_id f
  have ht := pre_singular_theta k (A:=A) (B:=T) (C:=T) f (Chain.id T.cochain)
  rw [e] at ht
  simpa only [firstIota_thetaClass,nativeSYThetaHZero31] using ht

#print axioms nativeSYQEvalHZero31
#print axioms nativeSYQEvalHZero_comp31
#print axioms nativeSYQEvalHZero_id31
#print axioms nativeSYQEvalHZero_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
end
