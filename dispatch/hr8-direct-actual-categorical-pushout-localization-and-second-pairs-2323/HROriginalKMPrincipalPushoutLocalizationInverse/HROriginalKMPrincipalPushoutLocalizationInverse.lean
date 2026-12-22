import HROriginalKMPrincipalPushoutLocalizationArrows

/-! Inverse identities from the two actual categorical pushouts and
the exact original/new principal localization, nothing about a tensor
implementation. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalPushoutLocalization

universe u
variable {R S E F T U L N W : Type u}
variable [CommRing R] [CommRing S] [CommRing E] [CommRing F] [CommRing T] [CommRing U]
variable [CommRing L] [CommRing N] [CommRing W] [Algebra E L] [Algebra T N]
variable (P : Data R S E F T U L N)

private theorem Data.whole_ext (f g : T →+* W)
    (hf : f.comp P.tS = g.comp P.tS) (hg : f.comp P.tE = g.comp P.tE) : f = g :=
  congrArg (fun k => k.hom) (P.tPush.hom_ext (congrArg CommRingCat.ofHom hf) (congrArg CommRingCat.ofHom hg))

private theorem Data.pair_ext (f g : U →+* W)
    (hf : f.comp P.uS = g.comp P.uS) (hg : f.comp P.uF = g.comp P.uF) : f = g :=
  congrArg (fun k => k.hom) (P.uPush.hom_ext (congrArg CommRingCat.ofHom hf) (congrArg CommRingCat.ofHom hg))

private theorem Data.toFromNew : P.toNew.comp P.fromNew = RingHom.id N := by
  letI := P.newLoc
  apply IsLocalization.ringHom_ext (Submonoid.powers (P.tE P.d))
  apply P.whole_ext
  · apply RingHom.ext
    intro x
    change P.toNew (P.fromNew (algebraMap T N (P.tS x))) = algebraMap T N (P.tS x)
    have h : P.m (P.tS x) = P.uS x := DFunLike.congr_fun P.mS x
    rw [P.fromNew_read, h, P.toNew_read_base]
  · apply RingHom.ext
    intro x
    change P.toNew (P.fromNew (algebraMap T N (P.tE x))) = algebraMap T N (P.tE x)
    have h : P.m (P.tE x) = P.uF (P.b x) := DFunLike.congr_fun P.mE x
    rw [P.fromNew_read, h, P.toNew_read_chart, P.chartToNew_read]

private theorem Data.fromToNew_chart_through_old :
    ((P.fromNew.comp P.toNew).comp P.uF).comp P.e.toRingHom = P.uF.comp P.e.toRingHom := by
  letI := P.oldLoc
  apply IsLocalization.ringHom_ext (Submonoid.powers P.d)
  apply RingHom.ext
  intro x
  change P.fromNew (P.toNew (P.uF (P.e (algebraMap E L x)))) = P.uF (P.e (algebraMap E L x))
  have h : P.e (algebraMap E L x) = P.b x := DFunLike.congr_fun P.read x
  have hm : P.m (P.tE x) = P.uF (P.b x) := DFunLike.congr_fun P.mE x
  rw [h, P.toNew_read_chart, P.chartToNew_read, P.fromNew_read, hm]

private theorem Data.fromToNew : P.fromNew.comp P.toNew = RingHom.id U := by
  apply P.pair_ext
  · apply RingHom.ext
    intro x
    change P.fromNew (P.toNew (P.uS x)) = P.uS x
    have h : P.m (P.tS x) = P.uS x := DFunLike.congr_fun P.mS x
    rw [P.toNew_read_base, P.fromNew_read, h]
  · apply RingHom.ext
    intro x
    obtain ⟨y, hy⟩ := P.e.surjective x
    rw [← hy]
    exact DFunLike.congr_fun P.fromToNew_chart_through_old y

def Data.principalEquiv : N ≃+* U :=
  RingEquiv.ofRingHom P.fromNew P.toNew P.fromToNew P.toFromNew

theorem Data.principalEquiv_reads (x : T) :
    P.principalEquiv (algebraMap T N x) = P.m x :=
  P.fromNew_read x

#print axioms Data.principalEquiv
#print axioms Data.principalEquiv_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalPushoutLocalization
