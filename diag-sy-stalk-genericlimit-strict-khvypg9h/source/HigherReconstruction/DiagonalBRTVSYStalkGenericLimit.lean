import HigherReconstruction.DiagonalBRTVSYStalkGenericDiagram
import HigherReconstruction.DiagonalBRTVSYStalkGenericFaceCancel
import Mathlib.Algebra.Colimit.Module

/-!
# The actual three signed direct-limit terms around degree zero

The differentials are the universal module direct-limit maps of
the actual normalized stage differentials. Their composite vanishes by
testing the canonical component maps; injectivity is not needed.
This is a three-term window, not the construction of all SY dg Hom degrees.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericLimit

open GenericDiagram (MinusRows ZeroRows PlusRows shiftMinus shiftZero shiftPlus
  incoming outgoing rise incoming_natural outgoing_natural)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (M N : Coh R)

abbrev MinusLimit := Module.DirectLimit (MinusRows k M N) (rise k (shiftMinus k M N))
abbrev ZeroLimit := Module.DirectLimit (ZeroRows k M N) (rise k (shiftZero k M N))
abbrev PlusLimit := Module.DirectLimit (PlusRows k M N) (rise k (shiftPlus k M N))

def jMinus (p : ℕ) : MinusRows k M N p →ₗ[k] MinusLimit k M N :=
  Module.DirectLimit.of k ℕ (MinusRows k M N) (rise k (shiftMinus k M N)) p

def jZero (p : ℕ) : ZeroRows k M N p →ₗ[k] ZeroLimit k M N :=
  Module.DirectLimit.of k ℕ (ZeroRows k M N) (rise k (shiftZero k M N)) p

def jPlus (p : ℕ) : PlusRows k M N p →ₗ[k] PlusLimit k M N :=
  Module.DirectLimit.of k ℕ (PlusRows k M N) (rise k (shiftPlus k M N)) p

def dIn : MinusLimit k M N →ₗ[k] ZeroLimit k M N :=
  Module.DirectLimit.map (incoming k M N) (incoming_natural k M N)

def dOut : ZeroLimit k M N →ₗ[k] PlusLimit k M N :=
  Module.DirectLimit.map (outgoing k M N) (outgoing_natural k M N)

theorem dIn_apply_of (p : ℕ) (x : MinusRows k M N p) :
    dIn k M N (jMinus k M N p x) = jZero k M N p (incoming k M N p x) :=
  Module.DirectLimit.map_apply_of (incoming k M N) (incoming_natural k M N) x

theorem dOut_apply_of (p : ℕ) (x : ZeroRows k M N p) :
    dOut k M N (jZero k M N p x) = jPlus k M N p (outgoing k M N p x) :=
  Module.DirectLimit.map_apply_of (outgoing k M N) (outgoing_natural k M N) x

theorem stage_dd (p : ℕ) : (outgoing k M N p).comp (incoming k M N p) = 0 := by
  cases p with
  | zero =>
      change (GenericTransition.dZero k M (N:=N) 0).comp
        (GenericTransition.dMinusStart k M (N:=N)) = 0
      rw [GenericTransition.dMinusStart, LinearMap.comp_zero]
  | succ p =>
      change (GenericTensorDescend.coface k R M (N:=N) (p+1) (p+1)).comp
        (-(GenericTensorDescend.coface k R M p (p+1))) = 0
      rw [LinearMap.comp_neg, GenericFaceCore.coface_square, neg_zero]

theorem limit_dd : (dOut k M N).comp (dIn k M N) = 0 := by
  apply Module.DirectLimit.hom_ext
  intro p
  apply LinearMap.ext
  intro x
  change dOut k M N (dIn k M N (jMinus k M N p x)) = 0
  have hz : outgoing k M N p (incoming k M N p x) = 0 :=
    LinearMap.congr_fun (stage_dd k M N p) x
  rw [dIn_apply_of, dOut_apply_of, hz, map_zero]

#print axioms dIn_apply_of
#print axioms dOut_apply_of
#print axioms stage_dd
#print axioms limit_dd

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericLimit
end
