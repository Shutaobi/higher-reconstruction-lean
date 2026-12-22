import HigherReconstruction.DiagonalBRTVCWBoundedSingularPreStage
import HigherReconstruction.DiagonalBRTVCWBoundedSingularHom
import HigherReconstruction.DiagonalBRTVCWBoundedFirstYPre

/-! Actual right Θ-composition on the full singular Hom complex,
descended along the actual signed Ω transition. The full singular
ingress and the first-Y right action strictly commute. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
open DiagonalTower (Chain)
open DiagonalClasses (H cls onH onH_cls)
open BoundedSingularStage (Carrier transitionLinear)
open BoundedSingularStageComplex (stageComplex)
open BoundedSingularPreStage (preLinear preChain pre_transition)
open BoundedSingularHom (Limit rise j differential differential_j firstIota firstIota_apply firstIota_thetaClass)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem pre_natural (f : Chain A.cochain B.cochain) (q : ℤ) (s t : ℕ) (h : s ≤ t) :
    (preLinear k (A:=A) (B:=B) (C:=C) f q t).comp (rise k B C q s t h) =
      (rise k A C q s t h).comp (preLinear k (A:=A) (B:=B) (C:=C) f q s) :=
  GenericDiagram.natural_iterates k
    (fun n => transitionLinear k (A:=B) (B:=C) q n)
    (fun n => transitionLinear k (A:=A) (B:=C) q n)
    (preLinear k (A:=A) (B:=B) (C:=C) f q)
    (fun n => LinearMap.ext fun a => pre_transition k (A:=A) (B:=B) (C:=C) f q n a)
    s t h

def preLimit (f : Chain A.cochain B.cochain) (q : ℤ) : Limit k B C q →ₗ[k] Limit k A C q :=
  Module.DirectLimit.map (preLinear k (A:=A) (B:=B) (C:=C) f q)
    (pre_natural k (A:=A) (B:=B) (C:=C) f q)

theorem pre_j (f : Chain A.cochain B.cochain) (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    preLimit k (A:=A) (B:=B) (C:=C) f q (j k B C q t a) =
      j k A C q t (BoundedSingularPreStage.pre k (A:=A) (B:=B) (C:=C) f q t a) :=
  Module.DirectLimit.map_apply_of (preLinear k (A:=A) (B:=B) (C:=C) f q)
    (pre_natural k (A:=A) (B:=B) (C:=C) f q) a

theorem pre_differential (f : Chain A.cochain B.cochain) (q : ℤ) :
    (differential k A C q).comp (preLimit k (A:=A) (B:=B) (C:=C) f q) =
      (preLimit k (A:=A) (B:=B) (C:=C) f (q+1)).comp (differential k B C q) := by
  apply Module.DirectLimit.hom_ext
  intro t
  apply LinearMap.ext
  intro a
  change differential k A C q (preLimit k (A:=A) (B:=B) (C:=C) f q (j k B C q t a)) =
    preLimit k (A:=A) (B:=B) (C:=C) f (q+1) (differential k B C q (j k B C q t a))
  rw [pre_j, differential_j, differential_j, pre_j]
  exact congrArg (j k A C (q+1) t) ((preChain k (A:=A) (B:=B) (C:=C) f t).comm q a)

def preFullChain (f : Chain A.cochain B.cochain) :
    Chain (BoundedSingularHom.cochain k B C) (BoundedSingularHom.cochain k A C) where
  app q := preLimit k (A:=A) (B:=B) (C:=C) f q
  comm q a := LinearMap.congr_fun (pre_differential k (A:=A) (B:=B) (C:=C) f q) a

theorem pre_firstIota (f : Chain A.cochain B.cochain) (q : ℤ) (a : BoundedTheta.Carrier k B C q) :
    (preFullChain k (A:=A) (B:=B) (C:=C) f).app q ((firstIota k B C).app q a) =
      (firstIota k A C).app q ((BoundedFirstYPre.preChain k (A:=A) (B:=B) (C:=C) f).app q a) :=
  pre_j k (A:=A) (B:=B) (C:=C) f q 0 a

theorem pre_singular_theta (f : Chain A.cochain B.cochain) (g : Chain B.cochain C.cochain) :
    onH (preFullChain k (A:=A) (B:=B) (C:=C) f) 0
      (onH (firstIota k B C) 0 (BoundedFirstY.thetaClass k (A:=B) (B:=C) g)) =
      onH (firstIota k A C) 0 (BoundedFirstY.thetaClass k (A:=A) (B:=C) (Chain.comp g f)) := by
  rw [firstIota_thetaClass, onH_cls, firstIota_thetaClass]
  apply congrArg (cls (BoundedSingularHom.cochain k A C) 0)
  apply Subtype.ext
  exact (pre_j k (A:=A) (B:=B) (C:=C) f 0 0 (BoundedTheta.thetaChain k (A:=B) (B:=C) g)).trans
    (congrArg (j k A C 0 0) (BoundedFirstYPre.pre_thetaChain k (A:=A) (B:=B) (C:=C) f g))

#print axioms preFullChain
#print axioms pre_firstIota
#print axioms pre_singular_theta
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
end
