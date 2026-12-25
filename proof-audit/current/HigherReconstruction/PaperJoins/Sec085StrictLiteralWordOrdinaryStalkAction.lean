import HigherReconstruction.PaperJoins.Sec085LiteralBoothWordComparisonAtColumn

/- Strict ordinary cochains in the original Drinfeld word category.
All identities below precede cohomology, localization and CW transport. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open CategoryTheory PointRecovery.Morita Characteristic.K.HExt.Polar BRTV
open BRTV.BoundedCoh BRTV.BoundedQuotient BRTV.SYStalk.StalkBounded
set_option autoImplicit false
set_option maxRecDepth 8000
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)
local notation "Tw" => nativeWordTable31 k K

/-- A strict homogeneous degree-zero arrow between two stalk complexes
is determined by its actual degree-zero component, not an H⁰ class. -/
private theorem nativeStalkHomogeneousAtZeroExt85 {N P : BRTV.Coh R}
    {a b : Homogeneous (object N) (object P) 0} (h : a 0 = b 0) : a=b := by
  funext i
  by_cases hi : i=0
  · subst i
    exact h
  · apply LinearMap.ext
    intro x
    letI : Subsingleton ((object N).cochain.X i) :=
      SYStalk.StalkComplex.nonzero_degree_trivial N i hi
    rw [Subsingleton.elim x 0,map_zero,map_zero]

def actualLiteralWordOrdinaryCycle85 {N P : BRTV.Coh R} (f : N.M →ₗ[R] P.M) :
    (Tw).ZMap (object N) (object P) 0 :=
  ⟨zeroWord k K (ordinary f).val,by
    change wordD31 k K (A:=object N) (B:=object P) 0
      (zeroWord k K (ordinary f).val) = 0
    rw [zeroWord31_d,(ordinary f).property,zeroWord31_zero]⟩

theorem actualLiteralWordOrdinaryId85 (N : BRTV.Coh R) :
    (actualLiteralWordOrdinaryCycle85 k K (N:=N) (P:=N) LinearMap.id).val =
      (Tw).id (object N) := by
  apply congrArg (zeroWord k K)
  exact nativeStalkHomogeneousAtZeroExt85 (N:=N) (P:=N) rfl

theorem actualLiteralWordOrdinaryComp85 {N P Q : BRTV.Coh R}
    (f : N.M →ₗ[R] P.M) (g : P.M →ₗ[R] Q.M) :
    (Tw).m (rfl : (0:ℤ)+0=0) (actualLiteralWordOrdinaryCycle85 k K g).val
      (actualLiteralWordOrdinaryCycle85 k K f).val =
      (actualLiteralWordOrdinaryCycle85 k K (g.comp f)).val := by
  change coneWordComp31 k K (rfl : (0:ℤ)+0=0) (zeroWord k K (ordinary g).val)
    (zeroWord k K (ordinary f).val) = zeroWord k K (ordinary (g.comp f)).val
  rw [coneWordComp31_zeroWords]
  rw [regrade_refl_word,ordinary_comp]

theorem actualLiteralWordOrdinaryZero85 (N P : BRTV.Coh R) :
    (actualLiteralWordOrdinaryCycle85 k K (N:=N) (P:=P) (0:N.M →ₗ[R] P.M)).val = 0 := by
  have h : (ordinary (M:=N) (N:=P) (0:N.M →ₗ[R] P.M)).val = 0 :=
    nativeStalkHomogeneousAtZeroExt85 (N:=N) (P:=P) rfl
  change zeroWord k K (ordinary (M:=N) (N:=P) (0:N.M →ₗ[R] P.M)).val = 0
  rw [h,zeroWord31_zero]

theorem actualLiteralWordOrdinaryAdd85 {N P : BRTV.Coh R}
    (f g : N.M →ₗ[R] P.M) :
    (actualLiteralWordOrdinaryCycle85 k K (f+g)).val =
      (actualLiteralWordOrdinaryCycle85 k K f).val +
      (actualLiteralWordOrdinaryCycle85 k K g).val := by
  have h : (ordinary (M:=N) (N:=P) (f+g)).val =
      (ordinary (M:=N) (N:=P) f).val + (ordinary (M:=N) (N:=P) g).val :=
    nativeStalkHomogeneousAtZeroExt85 (N:=N) (P:=P) rfl
  exact (congrArg (zeroWord k K) h).trans (zeroWord_add k K _ _)

theorem actualLiteralWordOrdinaryScalar85 {N P : BRTV.Coh R}
    (r : k) (f : N.M →ₗ[R] P.M) :
    (actualLiteralWordOrdinaryCycle85 k K ((algebraMap k R r) • f)).val =
      r • (actualLiteralWordOrdinaryCycle85 k K f).val := by
  have h : (ordinary (M:=N) (N:=P) ((algebraMap k R r) • f)).val =
      (algebraMap k R r) • (ordinary (M:=N) (N:=P) f).val :=
    nativeStalkHomogeneousAtZeroExt85 (N:=N) (P:=P) rfl
  apply (congrArg (zeroWord k K) h).trans
  let y : (block k K (object N) 0 (object P) (0:ℤ) : Type (u+1)) := ULift.up (ordinary f).val
  exact (wordIn k K (A:=object N) (B:=object P) 0 (0:ℤ)).map_smul r y

#print axioms actualLiteralWordOrdinaryId85
#print axioms actualLiteralWordOrdinaryComp85
#print axioms actualLiteralWordOrdinaryAdd85
#print axioms actualLiteralWordOrdinaryScalar85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end