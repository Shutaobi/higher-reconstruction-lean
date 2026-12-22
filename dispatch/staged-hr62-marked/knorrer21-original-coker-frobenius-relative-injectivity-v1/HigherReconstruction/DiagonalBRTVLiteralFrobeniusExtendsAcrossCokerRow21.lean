import HigherReconstruction.DiagonalBRTVLiteralFrobeniusCokerFreeCoverSlice21

/-! Actual relative injectivity for a finite projective target over an
ordinary exact row whose quotient is the same original literal Coker.
The finite-free cover and its dual exactness are concrete. No global
Frobenius or distinguished-triangle structure is an input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
universe u
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private theorem actualScalarExtendsFromProjectiveCover21
    {R X Y Z K J : Type u} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    [AddCommGroup K] [Module R K] [AddCommGroup J] [Module R J] [Module.Projective R J]
    (r : Slice R X Y Z) (e : Slice R K J Z) (he : e.Extends R) : r.Extends R := by
  intro v
  obtain ⟨l,hl⟩ := Module.projective_lifting_property r.p e.p r.onto
  have hl' (z : J) : r.p (l z) = e.p z := LinearMap.congr_fun hl z
  obtain ⟨k,hk⟩ := r.factor (l.comp e.i) (fun x => (hl' (e.i x)).trans (e.zero x))
  have hk' (x : K) : r.i (k x) = l (e.i x) := hk x
  obtain ⟨w,hw⟩ := he (v.comp k)
  let ι : K →ₗ[R] (X × J) := (-k).prod e.i
  let π : (X × J) →ₗ[R] Y := r.i.coprod l
  have hinj : Function.Injective ι := by
    intro x x' h
    exact e.inj (congrArg (fun z : X × J => z.2) h)
  have honto : Function.Surjective π := by
    intro y
    obtain ⟨z,hz⟩ := e.onto (r.p y)
    have hd : r.p (y-l z) = 0 := by rw [map_sub,hl',hz,sub_self]
    obtain ⟨x,hx⟩ := (r.exactness (y-l z)).mp hd
    refine ⟨(x,z),?_⟩
    change r.i x + l z = y
    rw [hx,sub_add_cancel]
  have hzero (x : K) : π (ι x) = 0 := by
    change r.i (-(k x)) + l (e.i x) = 0
    rw [map_neg,hk' x,neg_add_cancel]
  have hex (y : X × J) : π y = 0 ↔ ∃ x, ι x = y := by
    constructor
    · rcases y with ⟨x,z⟩
      intro h
      have h' : r.i x + l z = 0 := h
      have hz : e.p z = 0 := by
        calc
          e.p z = r.p (l z) := (hl' z).symm
          _ = r.p (r.i x + l z) := by rw [map_add,r.zero,zero_add]
          _ = r.p 0 := congrArg (fun y : Y => r.p y) h'
          _ = 0 := map_zero r.p
      obtain ⟨u,hu⟩ := (e.exactness z).mp hz
      refine ⟨u,Prod.ext ?_ hu⟩
      apply r.inj
      change r.i (-(k u)) = r.i x
      have hku : r.i (k u) = l z :=
        (hk' u).trans (congrArg (fun t : J => l t) hu)
      calc
        r.i (-(k u)) = -(l z) := (map_neg r.i _).trans (congrArg (fun y : Y => -y) hku)
        _ = 0 - l z := (zero_sub _).symm
        _ = (r.i x + l z) - l z := congrArg (fun y : Y => y-l z) h'.symm
        _ = r.i x := by simp
    · rintro ⟨x,hx⟩
      exact (congrArg (fun t : X × J => π t) hx).symm.trans (hzero x)
  let t : Slice R K (X × J) Y := ⟨ι,π,hinj,honto,hex⟩
  let m : (X × J) →ₗ[R] R := v.coprod w
  have hm (x : K) : m (t.i x) = 0 := by
    change v (-(k x)) + w (e.i x) = 0
    have h : w (e.i x) = v (k x) := hw x
    rw [map_neg,h,neg_add_cancel]
  obtain ⟨q,hq⟩ := t.descend m hm
  refine ⟨q,fun x => ?_⟩
  have h := hq (x,(0:J))
  change q (r.i x + l 0) = v x + w 0 at h
  simpa only [map_zero,add_zero] using h

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I]
  {F : P k I} (s : Fibre k R F) (Q : Z2.Label F)

theorem literalFrobenius_extendsScalarAcrossCokerRow21 (aAff : Affine F) (A B : Coh R)
    (r : Slice R A.M B.M (s.entryCok Q.down).M) : r.Extends R := by
  let J := s.literalShiftFreeCoh31 (Factor.literalSuspendFactor31 Q.down)
  letI : Module.Projective R J.M := literalShiftFreeCoh_projective21 s _
  let e : Slice R (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M J.M
      (s.entryCok Q.down).M := literalFrobeniusCokerFreeCoverSlice21 s Q aAff
  exact actualScalarExtendsFromProjectiveCover21 r e
    (literalFrobeniusCokerFreeCover_extendsR21 s Q aAff)

theorem literalFrobenius_extendsProjectiveAcrossCokerRow21 (aAff : Affine F) (A B P : Coh R)
    [Module.Projective R P.M] (r : Slice R A.M B.M (s.entryCok Q.down).M) :
    r.Extends P.M := by
  letI : Module.Finite R P.M := P.finite
  exact r.proj (X:=P.M) (literalFrobenius_extendsScalarAcrossCokerRow21 s Q aAff A B r)

#print axioms literalFrobenius_extendsScalarAcrossCokerRow21
#print axioms literalFrobenius_extendsProjectiveAcrossCokerRow21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
