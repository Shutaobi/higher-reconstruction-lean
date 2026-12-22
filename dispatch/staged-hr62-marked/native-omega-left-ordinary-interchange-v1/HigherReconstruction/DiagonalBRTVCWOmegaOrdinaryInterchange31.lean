import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryPlusOnePost31

/-! Two exact interchange rules used by the cone witness, restricted to
ordinary precomposition and the signed +1 ordinary postcomposition.
They hold on the literal carrier and its colimit, not by postulating
a general cup operation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31

open DiagonalTower (Chain)
open BoundedCoh (shiftOne31)
open BoundedSingularStage (Carrier idx)
open BoundedSingularHom (Limit j)
open BoundedSingularPostStage (postStage31 postTerm31)
open BoundedSingularPreStage (pre)
open BoundedSingularPre (preLimit pre_j)
open GenericRaw (eps)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C D : BoundedCoh R}

theorem ordinaryPre_comp_stage31 (f : Chain A.cochain B.cochain) (g : Chain B.cochain C.cochain)
    (q : ℤ) (t : ℕ) (a : Carrier k C D t q) :
    pre k (A:=A) (B:=B) (C:=D) f q t (pre k (A:=B) (B:=C) (C:=D) g q t a) =
      pre k (A:=A) (B:=C) (C:=D) (Chain.comp g f) q t a := by
  funext p i
  change ((a p i).comp (atStage k (M:=B.term i) (N:=C.term i) p (g.app i))).comp
      (atStage k (M:=A.term i) (N:=B.term i) p (f.app i)) =
    (a p i).comp (atStage k (M:=A.term i) (N:=C.term i) p ((g.app i).comp (f.app i)))
  rw [LinearMap.comp_assoc]
  exact congrArg (fun z => (a p i).comp z)
    (atStage_comp k (M:=A.term i) (N:=B.term i) (T:=C.term i) p (f.app i) (g.app i)).symm

theorem ordinaryPre_comp31 (f : Chain A.cochain B.cochain) (g : Chain B.cochain C.cochain)
    (q : ℤ) (x : Limit k C D q) :
    preLimit k (A:=A) (B:=B) (C:=D) f q (preLimit k (A:=B) (B:=C) (C:=D) g q x) =
      preLimit k (A:=A) (B:=C) (C:=D) (Chain.comp g f) q x := by
  have h : (preLimit k (A:=A) (B:=B) (C:=D) f q).comp (preLimit k (A:=B) (B:=C) (C:=D) g q) =
      preLimit k (A:=A) (B:=C) (C:=D) (Chain.comp g f) q := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change preLimit k (A:=A) (B:=B) (C:=D) f q
        (preLimit k (A:=B) (B:=C) (C:=D) g q (j k C D q t a)) =
      preLimit k (A:=A) (B:=C) (C:=D) (Chain.comp g f) q (j k C D q t a)
    rw [pre_j, pre_j, pre_j]
    exact congrArg (j k A D q t) (ordinaryPre_comp_stage31 k f g q t a)
  exact LinearMap.congr_fun h x

theorem postPlusOne_pre_stage31 (f : Chain A.cochain B.cochain)
    (g : Chain C.cochain (shiftOne31 D).cochain) (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    shiftTargetLinear31 k A D q t
        (postStage31 k (A:=A) (B:=C) (C:=shiftOne31 D) g q t
          (pre k (A:=A) (B:=B) (C:=C) f q t a)) =
      pre k (A:=A) (B:=B) (C:=D) f (q+1) t
        (shiftTargetLinear31 k B D q t (postStage31 k (A:=B) (B:=C) (C:=shiftOne31 D) g q t a)) := by
  funext p i
  let g0 := postTerm31 k (B:=C) (C:=shiftOne31 D) g t (idx q p t i)
  let f0 := atStage k (M:=A.term i) (N:=B.term i) p (f.app i)
  let u := targetShiftTerm31 k D q p t i
  change eps k t • u.comp (g0.comp ((a p i).comp f0)) =
      (eps k t • u.comp (g0.comp (a p i))).comp f0
  simp only [LinearMap.smul_comp,LinearMap.comp_assoc]

theorem postPlusOne_pre31 (f : Chain A.cochain B.cochain)
    (g : Chain C.cochain (shiftOne31 D).cochain) (q : ℤ) (x : Limit k B C q) :
    postOrdinaryPlusOne31 k (A:=A) (B:=C) (C:=D) g q
        (preLimit k (A:=A) (B:=B) (C:=C) f q x) =
      preLimit k (A:=A) (B:=B) (C:=D) f (q+1)
        (postOrdinaryPlusOne31 k (A:=B) (B:=C) (C:=D) g q x) := by
  have h : (postOrdinaryPlusOne31 k (A:=A) (B:=C) (C:=D) g q).comp
      (preLimit k (A:=A) (B:=B) (C:=C) f q) =
      (preLimit k (A:=A) (B:=B) (C:=D) f (q+1)).comp
        (postOrdinaryPlusOne31 k (A:=B) (B:=C) (C:=D) g q) := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change postOrdinaryPlusOne31 k (A:=A) (B:=C) (C:=D) g q
        (preLimit k (A:=A) (B:=B) (C:=C) f q (j k B C q t a)) =
      preLimit k (A:=A) (B:=B) (C:=D) f (q+1)
        (postOrdinaryPlusOne31 k (A:=B) (B:=C) (C:=D) g q (j k B C q t a))
    rw [pre_j, postOrdinaryPlusOne_j31, postOrdinaryPlusOne_j31, pre_j]
    exact congrArg (j k A D (q+1) t) (postPlusOne_pre_stage31 k f g q t a)
  exact LinearMap.congr_fun h x

#print axioms ordinaryPre_comp_stage31
#print axioms ordinaryPre_comp31
#print axioms postPlusOne_pre_stage31
#print axioms postPlusOne_pre31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31
end
