import HigherReconstruction.DiagonalRightCone
import HigherReconstruction.DiagonalBRTVNativeSizedRightComposition31

/-!
# Pulling maps off both cells of a right-module cone

The second cell has cochain degree −1. Both inclusions respect every
right homogeneous arrow; only the first is closed before imposing
a differential on the pair.
-/
namespace HigherReconstruction.DiagonalNativeSizedRight31
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,v} Λ}
    {M N P J : ModuleR Q} {n q t : ℤ}

namespace Cells
variable (f : Natural M N)

def fst : Natural N (coneOf f) where
  atObj X := {
    app n := (LinearMap.id : (N.c X).X n →ₗ[Λ] (N.c X).X n).prod 0
    comm n x := by
      change ((N.c X).d n x + (f.atObj X).app (n+1) 0,-(M.c X).d (n+1) 0) =
        ((N.c X).d n x,0)
      rw [map_zero,map_zero,neg_zero,add_zero] }
  natural n q t e g x := Prod.ext rfl (map_zero (M.act _ _ _ (shifted e) g)).symm

def sndApp (X : Q.Obj) (q t : ℤ) (e : -1+q=t) :
    (M.c X).X q →ₗ[Λ] ((coneOf f).c X).X t := by
  obtain ⟨rfl⟩ : t+1=q := by omega
  exact (0 : (M.c X).X (t+1) →ₗ[Λ] (N.c X).X t).prod LinearMap.id

theorem sndApp_eq (X : Q.Obj) (q : ℤ) (x : (M.c X).X (q+1)) :
    sndApp f X (q+1) q (by omega) x = (0,x) := by
  simp [sndApp]
  rfl

def snd : (maps M (coneOf f)).X (-1) :=
  ⟨fun X q t e => sndApp f X q t e.down,by
    intro X Y a r b c d ha hb hc hd g x
    obtain ⟨rfl⟩ : c+1=a := by omega
    obtain ⟨rfl⟩ : d+1=b := by omega
    rw [sndApp_eq,sndApp_eq]
    exact Prod.ext (map_zero (N.act _ _ _ hd g)).symm rfl⟩

theorem read_snd (z : (maps (coneOf f) J).X (n+1)) (X : Q.Obj)
    (e : n+1+q=t) (y : (M.c X).X (q+1)) :
    (times (show n+1 + -1=n by omega) z (snd f)).val X (q+1) t ⟨by omega⟩ y =
      z.val X q t ⟨e⟩ (0,y) := by
  rw [times_at _ _ _ _ _ (show -1+(q+1)=q by omega)]
  exact congrArg (z.val X q t ⟨e⟩) (sndApp_eq f X q y)

#print axioms fst
#print axioms snd
#print axioms read_snd
end Cells
end
end HigherReconstruction.DiagonalNativeSizedRight31
