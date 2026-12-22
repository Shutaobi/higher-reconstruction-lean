import HigherReconstruction.DiagonalDesuspend
import HigherReconstruction.DiagonalOrthogonalSolution
import HigherReconstruction.DiagonalDualShifts

/-! # Shifts and inverse shifts of orthogonal presentations -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}

namespace Up
variable (u : Up P N) (f : Natural P (suspend M))

def lowerApp (X : Q.Obj) (n : ℤ) : (N.c X).X n →ₗ[Λ] (M.c X).X n :=
  forNext (B:=fun n => (N.c X).X n →ₗ[Λ] (M.c X).X n)
    (fun q => ((f.atObj X).app q).comp (u.app X q).symm.toLinearMap) n

theorem lower_place (X : Q.Obj) (n : ℤ) (x : (P.c X).X n) :
    u.lowerApp f X (n+1) (u.app X n x) = (f.atObj X).app n x := by
  rw [lowerApp,forNext_eq]
  exact congrArg ((f.atObj X).app n) ((u.app X n).symm_apply_apply x)

def lowerMap : Natural N M where
  atObj X := {
    app := u.lowerApp f X
    comm n x := by
      obtain ⟨q,rfl⟩ : ∃ q : ℤ,n=q+1 := ⟨n-1,by omega⟩
      obtain ⟨z,rfl⟩ := (u.app X q).surjective x
      rw [lower_place,u.comm,map_neg,lower_place,← (f.atObj X).comm]
      exact (neg_neg _).symm }
  natural {X Z} n q t e g x := by
    obtain ⟨a,rfl⟩ : ∃ a : ℤ,n=a+1 := ⟨n-1,by omega⟩
    obtain ⟨b,rfl⟩ : ∃ b : ℤ,t=b+1 := ⟨t-1,by omega⟩
    obtain ⟨y,rfl⟩ := (u.app Z a).surjective x
    rw [← u.natural (show a+q=b by omega),lower_place,lower_place]
    exact f.natural _ _ _ (show a+q=b by omega) g y

theorem lower_quasi (hf : f.QuasiIso) : (u.lowerMap f).QuasiIso := by
  intro X
  constructor
  · intro n
    obtain ⟨m,rfl⟩ : ∃ m : ℤ,n=m+1 := ⟨n-1,by omega⟩
    intro y hy
    obtain ⟨x,hx,w,hw⟩ := (hf X).lift m y (by
      change -(M.c X).d (m+1+1) y = 0;rw [hy,neg_zero])
    refine ⟨u.app X (m+1) x,by rw [u.comm,hx,map_zero,neg_zero],-w,?_⟩
    change u.lowerApp f X (m+1+1) _ + _ = _
    rw [lower_place,map_neg]
    exact hw
  · intro n
    obtain ⟨m,rfl⟩ : ∃ m : ℤ,n=m+1 := ⟨n-1,by omega⟩
    rintro x hx ⟨w,hw⟩
    obtain ⟨a,rfl⟩ := (u.app X (m+1)).surjective x
    rw [u.comm,neg_eq_zero] at hx
    change (M.c X).d (m+1) w = u.lowerApp f X (m+1+1) _ at hw
    rw [lower_place] at hw
    obtain ⟨b,hb⟩ := (hf X).detect m a ((u.app X _).injective (hx.trans (map_zero _).symm))
      ⟨-w,by change -(M.c X).d (m+1) (-w) = _;rw [map_neg,neg_neg,hw]⟩
    exact ⟨-u.app X m b,by rw [map_neg,u.comm,hb,neg_neg]⟩

end Up

theorem Presented.unshift (h : Presented Y (suspend M)) : Presented Y M := by
  obtain ⟨P,hP,p,hp⟩ := h
  exact ⟨Lower.module P,(Lower.iso P).orthogonal_iff.mp hP,
    (Lower.iso P).lowerMap p,(Lower.iso P).lower_quasi p hp⟩

theorem Presented.shift (h : Presented Y M) : Presented Y (suspend M) := by
  obtain ⟨P,hP,p,hp⟩ := h
  refine ⟨suspend P,(Up.suspension P).orthogonal_iff.mpr hP,p.raise,?_⟩
  intro X
  constructor
  · intro n y hy
    obtain ⟨x,hx,w,hw⟩ := (hp X).lift (n+1) y (neg_eq_zero.mp hy)
    refine ⟨x,by exact neg_eq_zero.mpr hx,-w,?_⟩
    change (p.atObj X).app (n+1+1) x + -(M.c X).d (n+1) (-w) = _
    rw [map_neg,neg_neg,hw]
  · rintro n x hx ⟨w,hw⟩
    obtain ⟨a,ha⟩ := (hp X).detect (n+1) x (neg_eq_zero.mp hx)
      ⟨-w,by rw [map_neg];exact hw⟩
    exact ⟨-a,by change -(P.c X).d (n+1) (-a) = _;rw [map_neg,neg_neg,ha]⟩

#print axioms Presented.shift
#print axioms Presented.unshift
end
end HigherReconstruction.DiagonalEnriched
