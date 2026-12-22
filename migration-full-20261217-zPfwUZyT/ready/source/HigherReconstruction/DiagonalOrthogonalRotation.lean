import HigherReconstruction.DiagonalOrthogonalCone
import HigherReconstruction.DiagonalOrthogonalLower

/-! # Two vertices determine the third by the actual cone rotation -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}

variable (f : Natural M N)

def lastLeg : Natural (coneOf f) (suspend M) where
  atObj _ := { app _ := LinearMap.snd _ _ _,comm _ _ := rfl }
  natural _ _ _ _ _ _ := rfl

def rotate : Natural (coneOf (lastLeg f)) (suspend N) where
  atObj X := {
    app n := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _) +
      ((f.atObj X).app (n+1)).comp (LinearMap.fst _ _ _)
    comm n z := by
      change -(N.c X).d (n+1) (z.2.1 + (f.atObj X).app (n+1) z.1) =
        -((N.c X).d (n+1) z.2.1 + (f.atObj X).app (n+1+1) z.2.2) +
        (f.atObj X).app (n+1+1) (-(M.c X).d (n+1) z.1 + z.2.2)
      rw [map_add,(f.atObj X).comm,map_add,map_neg]
      abel }
  natural {X Z} n q t e g z := by
    change N.act _ _ _ (shifted e) g z.2.1 +
      (f.atObj X).app (t+1) (M.act _ _ _ (shifted e) g z.1) =
      N.act _ _ _ (shifted e) g (z.2.1 + (f.atObj Z).app (n+1) z.1)
    rw [f.natural,map_add]

theorem rotate_cover (X : Q.Obj) : Cover ((rotate f).atObj X) := by
  constructor
  · intro n y
    change (N.c X).X (n+1) at y
    refine ⟨(0,(y,0)),?_⟩
    change y + (f.atObj X).app (n+1) 0 = y
    rw [map_zero,add_zero]
  · intro n z hz hp
    change (M.c X).X (n+1+1) × (N.c X).X (n+1+1) × (M.c X).X (n+1+1+1) at z
    have ha : -(M.c X).d (n+1+1) z.1 + z.2.2 = 0 := congrArg Prod.fst hz
    have hb : z.2.1 + (f.atObj X).app (n+1+1) z.1 = 0 := hp
    refine ⟨(0,(0,z.1)),Prod.ext ?_ (Prod.ext ?_ ?_),?_⟩
    · change -(M.c X).d (n+1) 0 + z.1 = z.1
      rw [map_zero,neg_zero,zero_add]
    · change -((N.c X).d (n+1) 0 + (f.atObj X).app (n+1+1) z.1) = z.2.1
      rw [map_zero,zero_add]
      exact (eq_neg_of_add_eq_zero_left hb).symm
    · change -(-(M.c X).d (n+1+1) z.1) = _
      rw [neg_neg]
      exact neg_add_eq_zero.mp ha
    · change 0 + (f.atObj X).app (n+1) 0 = 0
      rw [map_zero,zero_add]

theorem Presented.extension (hm : Presented Y M) (hc : Presented Y (coneOf f)) :
    Presented Y N :=
  (Presented.forward (hc.cone hm.shift (lastLeg f)) (rotate f)
    (fun X => (rotate_cover f X).quasi)).unshift

#print axioms rotate_cover
#print axioms Presented.extension
end
end HigherReconstruction.DiagonalEnriched
