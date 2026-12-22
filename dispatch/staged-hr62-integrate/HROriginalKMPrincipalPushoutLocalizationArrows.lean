import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Localization.Away.Basic

/-! Localization of an already specified categorical ring pushout.
All chart/target morphisms are given by their checked actual squares.
No equality of separately inferred tensor-ring dictionaries is needed. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalPushoutLocalization

universe u
variable (R S E F T U L N : Type u)
variable [CommRing R] [CommRing S] [CommRing E] [CommRing F] [CommRing T] [CommRing U]
variable [CommRing L] [CommRing N] [Algebra E L] [Algebra T N]

structure Data where
  d : E
  r : R →+* S
  rE : R →+* E
  rF : R →+* F
  b : E →+* F
  tS : S →+* T
  tE : E →+* T
  uS : S →+* U
  uF : F →+* U
  m : T →+* U
  tPush : IsPushout (CommRingCat.ofHom r) (CommRingCat.ofHom rE)
    (CommRingCat.ofHom tS) (CommRingCat.ofHom tE)
  uPush : IsPushout (CommRingCat.ofHom r) (CommRingCat.ofHom rF)
    (CommRingCat.ofHom uS) (CommRingCat.ofHom uF)
  bOver : b.comp rE = rF
  mS : m.comp tS = uS
  mE : m.comp tE = uF.comp b
  e : L ≃+* F
  read : e.toRingHom.comp (algebraMap E L) = b
  oldLoc : IsLocalization.Away d L
  newLoc : IsLocalization.Away (tE d) N

variable {R S E F T U L N}
variable (P : Data R S E F T U L N)

private theorem Data.mapUnit : IsUnit (P.m (P.tE P.d)) := by
  have h : P.m (P.tE P.d) = P.uF (P.b P.d) := DFunLike.congr_fun P.mE P.d
  have h' : P.e (algebraMap E L P.d) = P.b P.d := DFunLike.congr_fun P.read P.d
  letI := P.oldLoc
  rw [h, ← h']
  exact (IsLocalization.Away.algebraMap_isUnit (S := L) P.d).map (P.uF.comp P.e.toRingHom)

def Data.fromNew : N →+* U := by
  letI := P.newLoc
  exact IsLocalization.Away.lift (S := N) (g := P.m) (P.tE P.d) P.mapUnit

theorem Data.fromNew_read (x : T) : P.fromNew (algebraMap T N x) = P.m x := by
  letI := P.newLoc
  exact IsLocalization.Away.lift_eq (S := N) (g := P.m) (P.tE P.d) P.mapUnit x

private theorem Data.localUnit : IsUnit (((algebraMap T N).comp P.tE) P.d) := by
  letI := P.newLoc
  exact IsLocalization.Away.algebraMap_isUnit (S := N) (P.tE P.d)

def Data.oldToNew : L →+* N := by
  letI := P.oldLoc
  exact IsLocalization.Away.lift (S := L) (g := (algebraMap T N).comp P.tE) P.d P.localUnit

theorem Data.oldToNew_read (x : E) : P.oldToNew (algebraMap E L x) = algebraMap T N (P.tE x) := by
  letI := P.oldLoc
  exact IsLocalization.Away.lift_eq (S := L) (g := (algebraMap T N).comp P.tE) P.d P.localUnit x

def Data.chartToNew : F →+* N := P.oldToNew.comp P.e.symm.toRingHom

theorem Data.chartToNew_read (x : E) : P.chartToNew (P.b x) = algebraMap T N (P.tE x) := by
  have h : P.e (algebraMap E L x) = P.b x := DFunLike.congr_fun P.read x
  change P.oldToNew (P.e.symm (P.b x)) = _
  rw [← h, RingEquiv.symm_apply_apply, P.oldToNew_read]

theorem Data.new_cocone :
    ((algebraMap T N).comp P.tS).comp P.r = P.chartToNew.comp P.rF := by
  have h : P.tS.comp P.r = P.tE.comp P.rE := congrArg (fun k => k.hom) P.tPush.w
  apply RingHom.ext
  intro x
  have hx : P.b (P.rE x) = P.rF x := DFunLike.congr_fun P.bOver x
  change algebraMap T N (P.tS (P.r x)) = P.chartToNew (P.rF x)
  rw [← hx, P.chartToNew_read]
  exact congrArg (algebraMap T N) (DFunLike.congr_fun h x)

def Data.toNew : U →+* N :=
  (P.uPush.desc (CommRingCat.ofHom ((algebraMap T N).comp P.tS)) (CommRingCat.ofHom P.chartToNew)
    (congrArg CommRingCat.ofHom P.new_cocone)).hom

theorem Data.toNew_read_base (s : S) : P.toNew (P.uS s) = algebraMap T N (P.tS s) :=
  DFunLike.congr_fun (congrArg (fun k => k.hom) (P.uPush.inl_desc
    (CommRingCat.ofHom ((algebraMap T N).comp P.tS)) (CommRingCat.ofHom P.chartToNew)
    (congrArg CommRingCat.ofHom P.new_cocone))) s

theorem Data.toNew_read_chart (f : F) : P.toNew (P.uF f) = P.chartToNew f :=
  DFunLike.congr_fun (congrArg (fun k => k.hom) (P.uPush.inr_desc
    (CommRingCat.ofHom ((algebraMap T N).comp P.tS)) (CommRingCat.ofHom P.chartToNew)
    (congrArg CommRingCat.ofHom P.new_cocone))) f

#print axioms Data.fromNew_read
#print axioms Data.chartToNew_read
#print axioms Data.toNew_read_base
#print axioms Data.toNew_read_chart

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalPushoutLocalization
