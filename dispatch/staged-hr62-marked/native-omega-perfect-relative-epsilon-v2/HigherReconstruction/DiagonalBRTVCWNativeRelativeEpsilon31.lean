import HigherReconstruction.DiagonalBRTVCWNativePerfectFullVanishing31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularPost31

/-! Actual relative coherence between two choices of nullhomotopies on
two native objects. For a literal closed native map u, the difference
Θ(u) ε − ε' Θ(u) is an exhibited boundary in the actual full SY Hom.
This is the same-model comparison needed before moving an inverse
across a genuine Fold square. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularHom

open CategoryTheory
open DiagonalTower (Chain)
open BoundedCoh (nativePerfectK31)
open BoundedSingularPostStage (postFullChain31 post_singular_theta31)
open BoundedSingularPre (preFullChain preLimit pre_j)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

private theorem actualTheta_pre_right_unit31 (u : Chain A.cochain B.cochain) :
    (preFullChain k (A:=A) (B:=B) (C:=B) u).app 0
        (thetaCycle k (A:=B) (B:=B) (Chain.id B.cochain)).val =
      (thetaCycle k (A:=A) (B:=B) u).val := by
  change preLimit k (A:=A) (B:=B) (C:=B) u 0
      (j k B B 0 0 (BoundedTheta.thetaChain k (A:=B) (B:=B) (Chain.id B.cochain))) =
    j k A B 0 0 (BoundedTheta.thetaChain k (A:=A) (B:=B) u)
  rw [pre_j]
  exact congrArg (j k A B 0 0)
    (BoundedFirstYPre.pre_thetaChain k (A:=A) (B:=B) (C:=B) u (Chain.id B.cochain))

private theorem actualTheta_post_left_unit31 (u : Chain A.cochain B.cochain) :
    (postFullChain31 k (A:=A) (B:=A) (C:=B) u).app 0
        (thetaCycle k (A:=A) (B:=A) (Chain.id A.cochain)).val =
      (thetaCycle k (A:=A) (B:=B) u).val := by
  have he : Chain.comp u (Chain.id A.cochain) = u := by
    change (𝟙 A ≫ (u : A ⟶ B)) = u
    exact Category.id_comp u
  exact (post_singular_theta31 k (A:=A) (B:=A) (C:=B) (Chain.id A.cochain) u).trans
    (congrArg (fun v => (thetaCycle k (A:=A) (B:=B) v).val) he)

theorem actual_native_epsilon_relative_boundary31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (hA : nativePerfectK31 R A) (u : Chain A.cochain B.cochain)
    (ε : Limit k A A (-1)) (δ : Limit k B B (-1))
    (hε : differential k A A (-1) ε =
      (thetaCycle k (A:=A) (B:=A) (Chain.id A.cochain)).val)
    (hδ : differential k B B (-1) δ =
      (thetaCycle k (A:=B) (B:=B) (Chain.id B.cochain)).val) :
    ∃ w : Limit k A B (-2), differential k A B (-2) w =
      (show Limit k A B (-1) from (postFullChain31 k (A:=A) (B:=A) (C:=B) u).app (-1) ε) -
      (show Limit k A B (-1) from (preFullChain k (A:=A) (B:=B) (C:=B) u).app (-1) δ) := by
  let P := postFullChain31 k (A:=A) (B:=A) (C:=B) u
  let Q := preFullChain k (A:=A) (B:=B) (C:=B) u
  let a : Limit k A B ((-2 : ℤ)+1) := P.app (-1) ε
  let b : Limit k A B ((-2 : ℤ)+1) := Q.app (-1) δ
  have ha : differential k A B (-1) a =
      (thetaCycle k (A:=A) (B:=B) u).val := by
    calc
      _ = P.app 0 (differential k A A (-1) ε) := P.comm (-1) ε
      _ = _ := by
        rw [hε]
        exact actualTheta_post_left_unit31 k u
  have hb : differential k A B (-1) b =
      (thetaCycle k (A:=A) (B:=B) u).val := by
    calc
      _ = Q.app 0 (differential k B B (-1) δ) := Q.comm (-1) δ
      _ = _ := by
        rw [hδ]
        exact actualTheta_pre_right_unit31 k u
  have hc : differential k A B ((-2 : ℤ)+1) (a-b) = 0 := by
    change differential k A B (-1) (a-b) = 0
    rw [map_sub,ha,hb,sub_self]
  exact nativePerfect_full_cycle_boundary31 k R A B hCW hA (-2) (a-b) hc

#print axioms actual_native_epsilon_relative_boundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularHom
end
