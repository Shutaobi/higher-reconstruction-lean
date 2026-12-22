import HigherReconstruction.DiagonalBRTVNativeHomotopyPushout31
import HigherReconstruction.DiagonalBRTVNativeKbQAcFactor

/-! Exact native left Ore square in the first localization. The map
B→Cone(f,-s) is a quasi-isomorphism if s is, by two applications of the
given componentwise quasi-isomorphism criterion. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativePushout31
open CategoryTheory
open DiagonalTower (Chain Quasi)
universe u
variable {R : Type u} [CommRing R]
variable {Z A B : BoundedCoh R}
variable (s : Chain Z.cochain A.cochain) (f : Chain Z.cochain B.cochain)

theorem pushInB_quasi31 (hs : Quasi s) : Quasi (pushInB31 s f) := by
  constructor
  · intro n y hy
    rcases y with ⟨⟨b,a⟩,z⟩
    rw [pushout_d31] at hy
    have hb : B.cochain.d (n+1) b + f.app (n+1+1) z = 0 :=
      congrArg (fun v : PushTerm31 Z A B (n+1+1) => v.1.1) hy
    have ha0 : A.cochain.d (n+1) a + -(s.app (n+1+1) z) = 0 :=
      congrArg (fun v : PushTerm31 Z A B (n+1+1) => v.1.2) hy
    have ha : A.cochain.d (n+1) a = s.app (n+1+1) z := by
      apply sub_eq_zero.mp
      rwa [sub_eq_add_neg]
    have hz : Z.cochain.d (n+1+1) z = 0 :=
      neg_eq_zero.mp (congrArg (fun v : PushTerm31 Z A B (n+1+1) => v.2) hy)
    obtain ⟨v,hv⟩ := hs.detect (n+1) z hz ⟨a,ha⟩
    have hc : A.cochain.d (n+1) (a - s.app (n+1) v) = 0 := by
      rw [map_sub, s.comm, hv, ha, sub_self]
    obtain ⟨x,hx,w,hw⟩ := hs.lift n (a - s.app (n+1) v) hc
    refine ⟨b + f.app (n+1) v + f.app (n+1) x, ?_, ((0,w),-(v+x)), ?_⟩
    · simp only [map_add, f.comm, hv, hx, hb, map_zero, add_zero]
    · change (((b + f.app (n+1) v + f.app (n+1) x, (0 : A.cochain.X (n+1))),
          (0 : Z.cochain.X (n+1+1))) : (pushout31 s f).cochain.X (n+1)) +
        (pushout31 s f).cochain.d n ((0,w),-(v+x)) = ((b,a),z)
      rw [pushout_d31]
      apply Prod.ext
      · apply Prod.ext
        · change b + f.app (n+1) v + f.app (n+1) x +
            (B.cochain.d n 0 + f.app (n+1) (-(v+x))) = b
          rw [map_zero, zero_add, map_neg, map_add]
          abel
        · change (0 : A.cochain.X (n+1)) +
            (A.cochain.d n w + -(s.app (n+1) (-(v+x)))) = a
          rw [zero_add, map_neg, neg_neg, map_add]
          calc
            _ = s.app (n+1) x + A.cochain.d n w + s.app (n+1) v := by abel
            _ = a := by rw [hw, sub_add_cancel]
      · change (0 : Z.cochain.X (n+1+1)) + -(Z.cochain.d (n+1) (-(v+x))) = z
        rw [zero_add, map_neg, neg_neg, map_add, hv, hx, add_zero]
  · rintro n x _ ⟨w,hw⟩
    rcases w with ⟨⟨b,a⟩,z⟩
    change (pushout31 s f).cochain.d n ((b,a),z) = ((x,0),0) at hw
    rw [pushout_d31] at hw
    have hb : B.cochain.d n b + f.app (n+1) z = x :=
      congrArg (fun v : PushTerm31 Z A B (n+1) => v.1.1) hw
    have ha0 : A.cochain.d n a + -(s.app (n+1) z) = 0 :=
      congrArg (fun v : PushTerm31 Z A B (n+1) => v.1.2) hw
    have ha : A.cochain.d n a = s.app (n+1) z := by
      apply sub_eq_zero.mp
      rwa [sub_eq_add_neg]
    have hz : Z.cochain.d (n+1) z = 0 :=
      neg_eq_zero.mp (congrArg (fun v : PushTerm31 Z A B (n+1) => v.2) hw)
    obtain ⟨v,hv⟩ := hs.detect n z hz ⟨a,ha⟩
    refine ⟨b + f.app n v, ?_⟩
    rw [map_add, f.comm, hv, hb]

theorem pushout_qAc_square31 :
    (qAc R).map (show Z ⟶ B from f) ≫
        (qAc R).map (show B ⟶ pushout31 s f from pushInB31 s f) =
      (qAc R).map (show Z ⟶ A from s) ≫
        (qAc R).map (show A ⟶ pushout31 s f from pushInA31 s f) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact NativeHomotopy.qAc_eq_of_nativeHomotopy (pushout_homotopy31 s f)

#print axioms pushInB_quasi31
#print axioms pushout_qAc_square31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativePushout31
end
