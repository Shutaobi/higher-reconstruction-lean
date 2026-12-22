import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31
import HigherReconstruction.DiagonalBRTVNativeBoundedHomotopy

/-! Literal cancellation for the ordinary quasi-isomorphisms in the
actual native bounded homotopy category. A map null after a quasi
denominator factors through its *real acyclic cone*, and is killed by
the actual target inclusion into its next mapping cone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open NativeHomotopy (NativeHomotopic)
open DiagonalTower (Chain Quasi)
open DiagonalEnriched (Acyclic)
universe u
variable {R : Type u} [CommRing R]
variable {A B Z : BoundedCoh R}

def chainConeTargetIn31 (f : A ⟶ B) : B ⟶ chainCone31 f :=
  chainFromCycle (NativeCone31.targetIn (ofChain (A:=A) (B:=B) f).val (ofChain f).property)
    (NativeCone31.targetIn_closed (ofChain (A:=A) (B:=B) f).val (ofChain f).property)

theorem chainConeTargetIn_quasi_of_acyclic31 (f : A ⟶ B) (hA : Acyclic A.cochain) :
    (quasiIso R) (chainConeTargetIn31 f) := by
  constructor
  · rintro n ⟨b,a⟩ h
    have hb : B.cochain.d (n+1) b + f.app (n+1+1) a = 0 := congrArg Prod.fst h
    have ha : -A.cochain.d (n+1+1) a = 0 := congrArg Prod.snd h
    obtain ⟨c,hc⟩ := hA (n+1) a (neg_eq_zero.mp ha)
    refine ⟨b + f.app (n+1) c, ?_, (0,-c), ?_⟩
    · rw [map_add,f.comm,hc,hb]
    · apply Prod.ext
      · change b + f.app (n+1) c + (B.cochain.d n 0 + f.app (n+1) (-c)) = b
        rw [map_zero,zero_add,map_neg,add_neg_cancel_right]
      · change 0 + -A.cochain.d (n+1) (-c) = a
        rw [zero_add,map_neg,neg_neg,hc]
  · rintro n b hb ⟨⟨w,a⟩,h⟩
    have ha : -A.cochain.d (n+1) a = 0 := congrArg Prod.snd h
    have hw : B.cochain.d n w + f.app (n+1) a = b := congrArg Prod.fst h
    obtain ⟨c,hc⟩ := hA n a (neg_eq_zero.mp ha)
    exact ⟨w + f.app n c,by rw [map_add,f.comm,hc,hw]⟩

private def chainConeFactorDiff31 (s : Z ⟶ A) (f g : A ⟶ B)
    (H : ∀ i, Z.cochain.X (i+1) →ₗ[R] B.cochain.X i)
    (hH : ∀ i x, f.app (i+1) (s.app (i+1) x) - g.app (i+1) (s.app (i+1) x) =
      B.cochain.d i (H i x) + H (i+1) (Z.cochain.d (i+1) x)) : chainCone31 s ⟶ B :=
  (show Chain (chainCone31 s).cochain B.cochain from {
    app i := ((f.app i - g.app i).comp (LinearMap.fst R _ _)) + (H i).comp (LinearMap.snd R _ _)
    comm i := by
      rintro ⟨a,z⟩
      change B.cochain.d i (f.app i a-g.app i a + H i z) =
        f.app (i+1) (A.cochain.d i a + s.app (i+1) z) -
        g.app (i+1) (A.cochain.d i a + s.app (i+1) z) + H (i+1) (-Z.cochain.d (i+1) z)
      rw [map_add,map_sub,f.comm,g.comm,map_add,map_add,map_neg]
      rw [← hH i z]
      abel })

theorem nativeQuasi_postcancel31 (s : Z ⟶ A) (hs : (quasiIso R) s) (f g : A ⟶ B)
    (h : NativeHomotopic (A:=Z) (B:=B) (s ≫ f) (s ≫ g)) :
    ∃ (C : BoundedCoh R) (t : B ⟶ C), (quasiIso R) t ∧
      NativeHomotopic (A:=A) (B:=C) (f ≫ t) (g ≫ t) := by
  obtain ⟨H,hH⟩ := h
  let j := chainConeFactorDiff31 s f g H hH
  let t := chainConeTargetIn31 j
  have hj : Acyclic (chainCone31 s).cochain := (chainCone31_acyclic_iff s).2 hs
  refine ⟨chainCone31 j,t,chainConeTargetIn_quasi_of_acyclic31 j hj,?_⟩
  refine ⟨fun i => (0 : A.cochain.X (i+1) →ₗ[R] B.cochain.X i).prod
    (LinearMap.id.prod (0 : A.cochain.X (i+1) →ₗ[R] Z.cochain.X (i+1+1))),?_⟩
  intro i x
  apply Prod.ext
  · change f.app (i+1) x - g.app (i+1) x = 0 + j.app (i+1) (x,0) + 0
    change f.app (i+1) x - g.app (i+1) x =
      0 + (f.app (i+1) x - g.app (i+1) x + H (i+1) 0) + 0
    rw [map_zero,add_zero,zero_add,add_zero]
  · change (0,0) = (-(A.cochain.d (i+1) x + s.app (i+1+1) 0),-(-Z.cochain.d (i+1+1) 0)) +
      (A.cochain.d (i+1) x,0)
    rw [map_zero,add_zero,neg_zero,neg_zero]
    exact Prod.ext (neg_add_cancel _).symm (zero_add _).symm

#print axioms chainConeTargetIn_quasi_of_acyclic31
#print axioms nativeQuasi_postcancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
