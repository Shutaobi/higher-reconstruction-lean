import HigherReconstruction.DiagonalBRTVNativeFibreFreeLiftPairStrict31
import HigherReconstruction.DiagonalBRTVNativeKoszulDerivedFunctor31
import HigherReconstruction.DiagonalBRTVActualKoszulHPrev31

/-! The actual two-slot lifted complex augments to the restriction of
the same original R-free complex. It has the same literal Cartier
kernel cycle primitive, even with nonzero lifted curvature T. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 DiagonalTower CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {A : BoundedCoh R} (e : NativeBoundedFreeFrames31 A)
variable [IsDomain (P k I)] (hF : F ≠ 0)
set_option maxRecDepth 4300

local notation "W" => nativeFreeLiftStrictK31 s e hF
local notation "B" => nativeKoszulObj31 s (nativeBoundedFreeFrameComplex31 e)

def nativeFreeLiftAugChain31 : Chain (W).base.cochain (B).base.cochain where
  app i := (nativeFibreFreeCoordsPi31 s (Fin (e i).rank)).comp (LinearMap.fst _ _ _)
  comm i x := by
    change (nativeBoundedFreeFrameComplex31 e).cochain.d i
      (nativeFibreFreeCoordsPi31 s (Fin (e i).rank) x.1) =
        nativeFibreFreeCoordsPi31 s (Fin (e (i+1)).rank) ((nativeFreeLiftPairD31 s e i x).1)
    rw [nativeFreeLiftPairD_read31]
    change _ = nativeFibreFreeCoordsPi31 s (Fin (e (i+1)).rank)
      (nativeFreeLiftD31 s e i x.1 + F • x.2)
    have hkill : nativeFibreFreeCoordsPi31 s (Fin (e (i+1)).rank) (F • x.2) = 0 := by
      funext j
      change s.π (F * x.2 j) = 0
      rw [map_mul,s.kill,zero_mul]
    rw [map_add,hkill,add_zero,nativeFreeLiftD_pi31]

def nativeFreeLiftAug31 : (W) ⟶ (B) :=
  ⟨nativeFreeLiftAugChain31 s e hF,fun i x => by
    change nativeFibreFreeCoordsPi31 s (Fin (e (target i (-1))).rank)
      ((nativeFreeLiftPairH31 s e hF i x).1) = 0
    rw [nativeFreeLiftPairH_read31]
    exact map_zero _⟩

theorem nativeFreeLiftAugCover31 : Cover (nativeFreeLiftAugChain31 s e hF) := by
  constructor
  · intro i y
    have hs : Function.Surjective (nativeFibreFreeCoordsPi31 s (Fin (e i).rank)) :=
      nativeFibreFreeCoordsPi_surj31 s
    obtain ⟨x,hx⟩ := hs y
    let z : (W).base.cochain.X i := (x,0)
    exact ⟨z,hx⟩
  · intro n x hx hp
    have hp' : nativeFibreFreeCoordsPi31 s (Fin (e (n+1)).rank) x.1 = 0 := hp
    obtain ⟨a,ha⟩ := (nativeFibreFreeCoordsPi_eqZero31 s x.1).1 hp'
    have hc : nativeFreeLiftD31 s e (n+1) x.1 + F • x.2 = 0 := congrArg Prod.fst hx
    have hc' : F • (nativeFreeLiftD31 s e (n+1) a + x.2) = 0 := by
      rw [smul_add,← map_smul,ha,hc]
    have hf0 : nativeFreeLiftMulF31 e F ((n+1)+1)
        (nativeFreeLiftD31 s e (n+1) a + x.2) =
      nativeFreeLiftMulF31 e F ((n+1)+1) 0 := hc'.trans (map_zero _).symm
    have hb : -nativeFreeLiftD31 s e (n+1) a = x.2 :=
      neg_eq_iff_add_eq_zero.mpr (nativeFreeLiftMulF_inj31 e hF ((n+1)+1) hf0)
    let z : (W).base.cochain.X n := (0,a)
    refine ⟨z,?_,?_⟩
    · change nativeFreeLiftPairD31 s e n z = x
      rw [nativeFreeLiftPairD_read31]
      apply Prod.ext
      · change nativeFreeLiftD31 s e n 0 + F • a = x.1
        rw [map_zero,zero_add,ha]
      · change -nativeFreeLiftT31 s e n 0 - nativeFreeLiftD31 s e (n+1) a = x.2
        rw [map_zero,neg_zero,zero_sub,hb]
    · change nativeFibreFreeCoordsPi31 s (Fin (e n).rank) 0 = 0
      exact map_zero _

theorem nativeFreeLiftAug_quasi31 : quasi31 F (nativeFreeLiftAug31 s e hF) :=
  (nativeFreeLiftAugCover31 s e hF).quasi

def nativeFreeLiftAugDerivedIso31 : (q31 F).obj (W) ≅ (q31 F).obj (B) := by
  let p := nativeFreeLiftAug31 s e hF
  letI : IsIso ((q31 F).map p) := q31_inverts p (nativeFreeLiftAug_quasi31 s e hF)
  exact asIso ((q31 F).map p)

#print axioms nativeFreeLiftAug31
#print axioms nativeFreeLiftAugCover31
#print axioms nativeFreeLiftAugDerivedIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
