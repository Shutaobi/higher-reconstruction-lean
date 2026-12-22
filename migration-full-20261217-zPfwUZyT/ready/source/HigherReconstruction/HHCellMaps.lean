import HigherReconstruction.HHCellModule
import HigherReconstruction.HHCellCone

/-!
# Maps on cohomology induced by the split graded terms

The first inclusion commutes with the differential. Projection to Q
is shifted by j and carries the sign (-1)^j on boundaries. The quotient
map below lands in the genuine cohomology of Q, as a left R-module.
-/
namespace HigherReconstruction.HHCells
open HHBarMap HHArityCone BarMarked BarCoderivation BarDesuspension BarTriangular
noncomputable section
universe u
variable {k A R Q X Y S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q}

open HHArityCone.Opposite
namespace Cell
variable {V : Target (oppositeSide P) X} {j : ℤ} (a : Cell V j) (q : HHSemi.Presents P) (i : ℤ)

def inclZ : Z V i →ₗ[k] Z a.cone i where
  toFun z := ⟨(z.val,0),a.base_wt z.property.1,by
    change a.cone.δ (z.val,0) = 0
    rw [a.base_d,LinearMap.mem_ker.mp z.property.2]
    rfl⟩
  map_add' x y := Subtype.ext (Prod.ext rfl (zero_add (0:Qᵐᵒᵖ)).symm)
  map_smul' c x := Subtype.ext (Prod.ext rfl (smul_zero c : c • (0 : Qᵐᵒᵖ) = 0).symm)

def inclK : H V i →ₗ[k] H a.cone i :=
  (LinearMap.range (boundary V i)).mapQ (LinearMap.range (boundary a.cone i)) (a.inclZ i) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,a.base_wt x.property⟩,Subtype.ext (a.base_d x.val)⟩)

theorem inclK_cls (z : Z V i) :
    a.inclK i (cls V i z) = cls a.cone i (a.inclZ i z) := rfl

def incl : CH V q i →ₗ[R] CH a.cone q i where
  toFun := a.inclK i
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨z,rfl⟩ := cls_surjective V i x
    change a.inclK i (leftH V i (q.rep r) (cls V i z)) =
      leftH a.cone i (q.rep r) (a.inclK i (cls V i z))
    rw [left_apply,inclK_cls,inclK_cls,left_apply]
    apply congrArg (cls a.cone i)
    exact Subtype.ext (a.base_act z.val _).symm

theorem incl_cls (z : Z V i) :
    a.incl q i (cls V i z) = cls a.cone i (a.inclZ i z) := rfl

theorem snd_cycle (z : Z a.cone i) : (oppositeSide P).dQ z.val.2 = 0 := by
  have h := LinearMap.mem_ker.mp z.property.2
  rw [a.cone_δ] at h
  have h' := congrArg Prod.snd h
  change koszulSign k j • (oppositeSide P).dQ z.val.2 = 0 at h'
  have e := congrArg (fun x : Qᵐᵒᵖ => koszulSign k j • x) h'
  dsimp only at e
  rwa [sign_smul_involutive,smul_zero] at e

def prZ : Z a.cone i →ₗ[k] HHSemi.cycles P (i-j) where
  toFun z := ⟨(toOpposite P).symm z.val.2, unop_grade P z.property.1.2,by
    change P.dQ ((toOpposite P).symm z.val.2) = 0
    rw [← unop_d,a.snd_cycle i z,map_zero]⟩
  map_add' x y := Subtype.ext (map_add (toOpposite P).symm x.val.2 y.val.2)
  map_smul' c x := Subtype.ext (map_smul (toOpposite P).symm c x.val.2)

theorem prZ_boundary (x : a.cone.weight (i-1)) :
    a.prZ i (boundary a.cone i x) ∈ LinearMap.range (HHSemi.boundary P (i-j)) := by
  let y := koszulSign k j • (toOpposite P).symm x.val.2
  have hy : y ∈ P.weight (i-j-1) := by
    rw [show i-j-1 = i-1-j by omega]
    exact Submodule.smul_mem _ _ (unop_grade P x.property.2)
  refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
  change P.dQ (koszulSign k j • (toOpposite P).symm x.val.2) =
    (toOpposite P).symm (koszulSign k j • (oppositeSide P).dQ x.val.2)
  rw [map_smul,map_smul,unop_d]

def prK : H a.cone i →ₗ[k] HHSemi.Cohom P (i-j) :=
  (LinearMap.range (boundary a.cone i)).mapQ (LinearMap.range (HHSemi.boundary P (i-j)))
    (a.prZ i) (by
      rintro _ ⟨x,rfl⟩
      exact a.prZ_boundary i x)

theorem prK_cls (z : Z a.cone i) :
    a.prK i (cls a.cone i z) = HHSemi.cls P (i-j) (a.prZ i z) := rfl

def pr : CH a.cone q i →ₗ[R] q.Graded (i-j) where
  toFun := a.prK i
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨z,rfl⟩ := cls_surjective a.cone i x
    change a.prK i (leftH a.cone i (q.rep r) (cls a.cone i z)) =
      HHSemi.leftCohom P (i-j) (q.rep r) (a.prK i (cls a.cone i z))
    rw [left_apply,prK_cls,prK_cls,HHSemi.left_apply]
    apply congrArg (HHSemi.cls P (i-j))
    exact Subtype.ext (unop_mul0 P (q.rep r).property (j:=i-j) (y:=z.val.2) z.property.1.2)

theorem pr_cls (z : Z a.cone i) :
    a.pr q i (cls a.cone i z) = HHSemi.cls P (i-j) (a.prZ i z) := rfl

end Cell
end
end HigherReconstruction.HHCells
