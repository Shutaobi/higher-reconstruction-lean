import HigherReconstruction.DiagonalNilShift
noncomputable section
namespace HigherReconstruction.PointRecovery
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {M N U V : Probe A p}
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
namespace Cones


variable {r s : A} (e : Extension U V) (h : Kills U.obj r) (g : Kills V.obj s)
theorem base_smul (f : U.space →ₗ[Periodic A] V.space) (r : A) (x : U.space) :
    f (r • x) = r • f x := by
  rw [← IsScalarTower.algebraMap_smul (Periodic A) r x,map_smul,
    IsScalarTower.algebraMap_smul]

theorem offdiag (x : U.space) :
    s • e.f (h.H x) - V.obj.D (g.H (e.f (h.H x))) - g.H (e.f (h.H (U.obj.D x))) +
      r • g.H (e.f x) = 0 := by
  have a := g.eqn (e.f (h.H x))
  have m : V.obj.D (e.f (h.H x)) = -e.f (U.obj.D (h.H x)) :=
    eq_neg_of_add_eq_zero_right (e.anti (h.H x))
  rw [m,map_neg] at a
  have b := congrArg (fun u => g.H (e.f u)) (h.eqn x)
  dsimp only at b
  rw [map_add,map_add,base_smul,base_smul] at b
  rw [← a,← b]
  abel

def kills : Kills e.join.obj (r*s) where
  H := homotopy e h g
  degree n := by
    rintro ⟨x,y⟩ hxy
    refine ⟨(U.obj.part _).smul_mem _ (h.degree n x hxy.1),
      (V.obj.part _).sub_mem ((V.obj.part _).smul_mem _ (g.degree n y hxy.2))
        (g.degree n _ ?_)⟩
    simpa only [sub_add_cancel] using e.grade _ _ (h.degree n x hxy.1)
  eqn := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · change U.obj.D (s • h.H x) + s • h.H (U.obj.D x) = (r*s) • x
      rw [base_smul,← smul_add,h.eqn,mul_comm,mul_smul]
    · change e.f (s • h.H x) + V.obj.D (r • g.H y - g.H (e.f (h.H x))) +
        (r • g.H (e.f x + V.obj.D y) - g.H (e.f (h.H (U.obj.D x)))) = (r*s) • y
      rw [base_smul,map_sub,base_smul,map_add,smul_add,mul_smul,← g.eqn y,smul_add]
      have a := offdiag e h g x
      rw [← zero_add (r • V.obj.D (g.H y) + r • g.H (V.obj.D y)),← a]
      abel

#print axioms offdiag
#print axioms kills
end Cones
end HigherReconstruction.PointRecovery
end
