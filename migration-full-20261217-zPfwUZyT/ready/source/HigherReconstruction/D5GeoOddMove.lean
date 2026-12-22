import HigherReconstruction.D5GeoFoldActions

/-! Conjugating both mixed actions along one specified linear identification. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre

universe u

namespace Transport

variable {K B X Y : Type u} [Field K] [Ring B] [Algebra K B]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (a : FixedPhi.Actions K K B X) (e : X ≃ₗ[K] Y)

def moved : FixedPhi.Actions K K B Y where
  L := LinearMap.mk₂ K (fun b y => e (a.L b (e.symm y)))
    (fun x x' y => by dsimp only; rw [map_add,LinearMap.add_apply,map_add])
    (fun c x y => by dsimp only; rw [map_smul,LinearMap.smul_apply,map_smul])
    (fun x y y' => by dsimp only; rw [map_add,map_add,map_add])
    (fun c x y => by dsimp only; rw [map_smul,map_smul,map_smul])
  R := LinearMap.mk₂ K (fun y b => e (a.R (e.symm y) b))
    (fun y y' x => by dsimp only; rw [map_add,map_add,LinearMap.add_apply,map_add])
    (fun c y x => by dsimp only; rw [map_smul,map_smul,LinearMap.smul_apply,map_smul])
    (fun y x x' => by dsimp only; rw [map_add,map_add])
    (fun c y x => by dsimp only; rw [map_smul,map_smul])
  L_one y := by change e (a.L 1 (e.symm y))=y; rw [a.L_one,e.apply_symm_apply]
  R_one y := by change e (a.R (e.symm y) 1)=y; rw [a.R_one,e.apply_symm_apply]
  L_mul x y z := by
    change e (a.L (x*y) (e.symm z))=e (a.L x (e.symm (e (a.L y (e.symm z)))))
    rw [a.L_mul,e.symm_apply_apply]
  R_mul z x y := by
    change e (a.R (e.symm z) (x*y))=e (a.R (e.symm (e (a.R (e.symm z) x))) y)
    rw [a.R_mul,e.symm_apply_apply]
  LR x z y := by
    change e (a.L x (e.symm (e (a.R (e.symm z) y))))=e (a.R (e.symm (e (a.L x (e.symm z)))) y)
    rw [e.symm_apply_apply,e.symm_apply_apply,a.LR]
  L_c c b y := by
    change e (a.L b (e.symm (c • y)))=c • e (a.L b (e.symm y))
    rw [map_smul,a.L_c,map_smul]
  R_c c y b := by
    change e (a.R (e.symm (c • y)) b)=c • e (a.R (e.symm y) b)
    rw [map_smul,a.R_c,map_smul]

theorem left (b : B) (x : X) : (moved a e).left b (e x)=e (a.left b x) := by
  change e (a.L b (e.symm (e x)))=_
  rw [e.symm_apply_apply]
  rfl

theorem right (x : X) (b : B) : (moved a e).right (e x) b=e (a.right x b) := by
  change e (a.R (e.symm (e x)) b)=_
  rw [e.symm_apply_apply]
  rfl

end Transport
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
