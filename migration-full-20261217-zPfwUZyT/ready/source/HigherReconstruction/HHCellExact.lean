import HigherReconstruction.HHCellMaps

/-!
# Exactness and Noetherianity of the actual dg cone

A primitive for the second component, corrected by (-1)^j, removes it.
This realizes the only exactness segment needed to propagate finite
generation. The upper-degree surjection uses nonpositivity, not an
assumed bound on cycles in the module.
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

theorem pr_incl (x : CH V q i) : a.pr q i (a.incl q i x) = 0 := by
  obtain ⟨z,rfl⟩ := cls_surjective V i x
  rw [incl_cls,pr_cls]
  have e : a.prZ i (a.inclZ i z) = 0 := Subtype.ext (map_zero (toOpposite P).symm)
  rw [e,map_zero]

theorem correct (z : Z a.cone i) (hz : a.pr q i (cls a.cone i z) = 0) :
    ∃ w : a.cone.weight (i-1), (a.cone.δ w.val).2 = z.val.2 := by
  rw [pr_cls,HHSemi.cls_zero] at hz
  obtain ⟨y,hy,e⟩ := hz
  change P.dQ y = (toOpposite P).symm z.val.2 at e
  let b := koszulSign k j • toOpposite P y
  have hb : b ∈ (oppositeSide P).weight (i-1-j) := by
    rw [show i-1-j = i-j-1 by omega]
    exact Submodule.smul_mem _ _ (op_grade P hy)
  refine ⟨⟨(0,b),Submodule.zero_mem _,hb⟩,?_⟩
  change koszulSign k j • (oppositeSide P).dQ (koszulSign k j • toOpposite P y) = z.val.2
  rw [map_smul,sign_smul_involutive,← toOpposite_dQ,e,LinearEquiv.apply_symm_apply]

theorem in_base (z : Z a.cone i) (hz : z.val.2 = 0) :
    ∃ x : Z V i, a.inclZ i x = z := by
  have h := LinearMap.mem_ker.mp z.property.2
  rw [cone_δ,hz,map_zero,LinearMap.zero_apply,add_zero] at h
  exact ⟨⟨z.val.1,z.property.1.1,congrArg Prod.fst h⟩,Subtype.ext (Prod.ext rfl hz.symm)⟩

theorem exact :
    LinearMap.range (a.incl q i) = LinearMap.ker (a.pr q i) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact a.pr_incl q i x
  · intro y hy
    obtain ⟨z,rfl⟩ := cls_surjective a.cone i y
    obtain ⟨w,hw⟩ := a.correct q i z hy
    have h : (z - boundary a.cone i w).val.2 = 0 := sub_eq_zero.mpr hw.symm
    obtain ⟨x,hx⟩ := a.in_base i _ h
    have hzero : cls a.cone i (boundary a.cone i w) = 0 :=
      (cls_zero a.cone _).mpr ⟨w.val,w.property,rfl⟩
    exact ⟨cls V i x,by rw [incl_cls,hx,map_sub,hzero,sub_zero]⟩

theorem finite [IsNoetherianRing R] (h : Module.Finite R (CH V q i))
    (hq : Module.Finite R (q.Graded (i-j))) : Module.Finite R (CH a.cone q i) := by
  haveI := isNoetherian_of_range_eq_ker (a.incl q i) (a.pr q i) (a.exact q i)
  infer_instance

theorem onto (hi : j < i) : Function.Surjective (a.incl q i) := by
  intro y
  have h : y ∈ LinearMap.ker (a.pr q i) :=
    (HHSemi.cohom_nonpositive P (i:=i-j) (by omega)).elim _ _
  rw [← a.exact q i] at h
  exact h

def cycle : Z V (j+1) := ⟨a.x,a.wt,a.closed⟩

theorem kills : a.incl q (j+1) (cls V (j+1) a.cycle) = 0 := by
  rw [incl_cls,cls_zero]
  exact ⟨(0,1),by rw [show j+1-1 = j by omega]; exact a.gen_wt,a.gen_d⟩

include q in
theorem preserves (h : ExactFrom V i) (hi : j < i) : ExactFrom a.cone i := by
  rw [exact_iff] at h ⊢
  intro l hl y
  obtain ⟨x,rfl⟩ := a.onto q l (by omega) y
  rw [h _ hl x,map_zero]

end Cell
end
end HigherReconstruction.HHCells
