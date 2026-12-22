import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31
import HigherReconstruction.DiagonalTowerComplex

/-! The actual mapping cone of a termwise short exact inclusion is
quasi-isomorphic to its actual quotient. The verification is elementwise
on the existing two cone slots, without an abstract triangulated rule. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain Cover Quasi)
universe u
variable {S : Type u} [CommRing S]
variable {K E M : BoundedCoh S}

structure NativeTermwiseSES31 (j : K ⟶ E) (p : E ⟶ M) : Prop where
  kill (n : ℤ) (x : K.cochain.X n) : p.app n (j.app n x) = 0
  inject (n : ℤ) : Function.Injective (j.app n)
  onto (n : ℤ) : Function.Surjective (p.app n)
  kernel (n : ℤ) (y : E.cochain.X n) : p.app n y = 0 → ∃ x, j.app n x = y

variable {j : K ⟶ E} {p : E ⟶ M} (e : NativeTermwiseSES31 j p)

def nativeTermwiseSESConeAug31 : chainCone31 j ⟶ M :=
  (show Chain (chainCone31 j).cochain M.cochain from {
    app n := (p.app n).comp (LinearMap.fst S _ _)
    comm n z := by
      change M.cochain.d n (p.app n z.1) =
        p.app (n+1) (E.cochain.d n z.1 + j.app (n+1) z.2)
      rw [p.comm,map_add,e.kill,add_zero] })

theorem nativeTermwiseSESConeAug_read31 (n : ℤ) (y : E.cochain.X n) (x : K.cochain.X (n+1)) :
    (nativeTermwiseSESConeAug31 e).app n (y,x) = p.app n y := rfl

theorem nativeTermwiseSESConeAug_cover31 : Cover (nativeTermwiseSESConeAug31 e) := by
  constructor
  · intro n z
    obtain ⟨y,hy⟩ := e.onto n z
    exact ⟨(y,0),hy⟩
  · intro n q hq hzero
    obtain ⟨x,hx⟩ := e.kernel (n+1) q.1 hzero
    have hd : E.cochain.d (n+1) q.1 + j.app (n+1+1) q.2 = 0 :=
      congrArg Prod.fst hq
    have ht : -K.cochain.d (n+1) x = q.2 := by
      apply e.inject (n+1+1)
      rw [map_neg,← j.comm,hx]
      calc
        _ = -E.cochain.d (n+1) q.1 +
              (E.cochain.d (n+1) q.1 + j.app (n+1+1) q.2) := by
          rw [hd,add_zero]
        _ = j.app (n+1+1) q.2 := by rw [← add_assoc,neg_add_cancel,zero_add]
    refine ⟨(0,x),Prod.ext ?_ ht,?_⟩
    · change E.cochain.d n 0 + j.app (n+1) x = q.1
      rw [map_zero,zero_add,hx]
    · change p.app n 0 = 0
      exact map_zero _

theorem nativeTermwiseSESConeAug_quasi31 :
    (quasiIso S) (nativeTermwiseSESConeAug31 e) :=
  (nativeTermwiseSESConeAug_cover31 e).quasi

#print axioms nativeTermwiseSESConeAug31
#print axioms nativeTermwiseSESConeAug_read31
#print axioms nativeTermwiseSESConeAug_cover31
#print axioms nativeTermwiseSESConeAug_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
