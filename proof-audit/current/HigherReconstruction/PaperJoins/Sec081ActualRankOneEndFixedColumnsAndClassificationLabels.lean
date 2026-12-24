import HigherReconstruction.PaperJoins.Sec081OriginalGammaRankOneMarkAndFiniteFromSameOppositeMcKayEnd
import HigherReconstruction.D5GeoCechColumnQuotient
import HigherReconstruction.GMSummand
import HigherReconstruction.HJClass

/-! The original rank-one free vertex identifies all actual fixed
columns with the ranges of the SAME Γ End action. The same algebra
equivalence transports these columns without relabelling. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open HigherReconstruction.D5ActualAffine
universe u
variable {R A B W : Type u} [CommRing R] [Ring A] [Algebra R A]
  [Ring B] [Algebra R B] [AddCommGroup W] [Module R W]

/-- This is evaluation at the actual free unit u, on the actual marked
two-sided fixed column. Its inverse is the actual rank-one operator
with the same λ and the indicated actual range vector. -/
def originalActualFixedColumnToOwnPhysicalRange81
    (φ : A≃ₐ[R]Module.End R W) (ei e0 : A)
    (idem : ei*ei=ei) (l : W→ₗ[R]R) (v : W) (lv : l v=1)
    (mark : φ e0=originalMarkedRankOneOp81 l v) :
    fixed (R:=R) ei e0 ≃ₗ[R] LinearMap.range (φ ei) := by
  let F := fixed (R:=R) ei e0
  let T := LinearMap.range (φ ei)
  have hv : φ e0 v=v := by rw [mark]; change l v • v=v; rw [lv,one_smul]
  have fixedread (x : F) (w : W) :
      φ ei (φ x.val (φ e0 w))=φ x.val w := by
    have h := (mem_fixed ei e0 x.val).mp x.property
    have hh : φ ei*φ x.val*φ e0=φ x.val := by rw [←map_mul,←map_mul,h]
    exact DFunLike.congr_fun hh w
  have atUnit (x : F) : φ ei (φ x.val v)=φ x.val v := by
    simpa only [hv] using fixedread x v
  have rankread (x : F) (w : W) : φ x.val w=l w • φ x.val v := by
    have h := fixedread x w
    rw [mark] at h
    change φ ei (φ x.val (l w • v))=φ x.val w at h
    rw [(φ x.val).map_smul,(φ ei).map_smul,atUnit] at h
    exact h.symm
  let U : F→ₗ[R]W :=
    (LinearMap.applyₗ (R:=R) v).comp (φ.toLinearMap.comp F.subtype)
  let V : F→ₗ[R]T := U.codRestrict T (fun x => ⟨φ x.val v,atUnit x⟩)
  refine LinearEquiv.ofBijective V ⟨?_,?_⟩
  · intro x y h
    have hh : φ x.val v=φ y.val v := congrArg Subtype.val h
    apply Subtype.ext
    apply φ.injective
    apply LinearMap.ext
    intro w
    calc
      φ x.val w = l w • φ x.val v := rankread x w
      _ = l w • φ y.val v := congrArg (fun z : W => l w • z) hh
      _ = φ y.val w := (rankread y w).symm
  · intro z
    have fixz : φ ei z.val=z.val := by
      obtain ⟨w,hw⟩ := z.property
      rw [←hw]
      exact DFunLike.congr_fun ((map_mul φ ei ei).symm.trans (congrArg φ idem)) w
    let g := originalMarkedRankOneOp81 l z.val
    have hG : φ.symm g∈F := by
      apply (mem_fixed ei e0 _).mpr
      apply φ.injective
      rw [map_mul,map_mul,φ.apply_symm_apply,mark]
      apply LinearMap.ext
      intro w
      change φ ei (l (l w • v) • z.val)=l w • z.val
      rw [l.map_smul,lv,smul_eq_mul,mul_one,(φ ei).map_smul,fixz]
    refine ⟨⟨φ.symm g,hG⟩,?_⟩
    apply Subtype.ext
    change φ (φ.symm g) v=z.val
    rw [φ.apply_symm_apply]
    change l v • z.val=z.val
    rw [lv,one_smul]

/-- An actual algebra comparison respecting the old End scalars transports
the old-marked fixed column, without a separate choice of module model. -/
def originalActualFixedColumnAlongSameAlgEquiv81
    (ψ : A≃ₐ[R]B) (a b : A) :
    fixed (R:=R) a b ≃ₗ[R] fixed (R:=R) (ψ a) (ψ b) := by
  let F := fixed (R:=R) a b
  let G := fixed (R:=R) (ψ a) (ψ b)
  let f : F→ₗ[R]G := (ψ.toLinearMap.comp F.subtype).codRestrict G (fun x => by
    apply (mem_fixed _ _ _).mpr
    change ψ a*ψ x.val*ψ b=ψ x.val
    rw [←map_mul,←map_mul,(mem_fixed _ _ _).mp x.property])
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    apply Subtype.ext
    exact ψ.injective (congrArg Subtype.val h)
  · intro y
    have h : ψ.symm y.val∈F := by
      apply (mem_fixed _ _ _).mpr
      apply ψ.injective
      rw [map_mul,map_mul,ψ.apply_symm_apply,(mem_fixed _ _ _).mp y.property]
    exact ⟨⟨ψ.symm y.val,h⟩,Subtype.ext (ψ.apply_symm_apply _)⟩

#print axioms originalActualFixedColumnToOwnPhysicalRange81
#print axioms originalActualFixedColumnAlongSameAlgEquiv81
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay
open FiniteQuotient.Recognition.Periodic
universe u
variable {R : Type u} [CommRing R] [IsLocalRing R]
  {I : Type} {A B : I→Type u}
  [∀ i,AddCommGroup (A i)] [∀ i,Module R (A i)]
  [∀ i,AddCommGroup (B i)] [∀ i,Module R (B i)]

omit [IsLocalRing R] in
private theorem actualSameFormAlongLabelledLinearEquivs81
    (E : ∀ i,A i≃ₗ[R]B i)
    {M : Type u} [AddCommGroup M] [Module R M] {l : List I}
    (h : Form R A M l) : Form R B M l := by
  induction h with
  | free => exact Form.free _
  | term i => exact Form.via (E i).symm (Form.term i)
  | prod _ _ ihL ihR => exact Form.prod ihL ihR
  | via e _ ih => exact Form.via e ih

/-- Transfer the *same labels*, not an unmarked reclassification,
along the exact fixed-column linear comparisons. -/
theorem originalActualClassificationAlongSameMarkedColumns81
    (E : ∀ i,A i≃ₗ[R]B i) (C : Classification R A) :
    Classification R B := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    letI := C.finite i
    exact Module.Finite.of_surjective (E i).toLinearMap (E i).surjective
  · intro i
    obtain ⟨l,hl,hm,hw,z,hz⟩ := C.depth i
    have w := Depth.Trace.retract (E i).symm.toLinearMap (E i).toLinearMap
      (LinearMap.ext fun _ => (E i).apply_symm_apply _) l hw
    have nz : E i z∉Depth.part l (B i) := by
      intro bad
      have q := Depth.maps l (E i).symm.toLinearMap bad
      apply hz
      change (E i).symm (E i z)∈Depth.part l (A i) at q
      rwa [(E i).symm_apply_apply] at q
    exact ⟨l,hl,hm,w,E i z,nz⟩
  · intro M _ _ _ dep
    obtain ⟨l,h⟩ := C.decompose M dep
    exact ⟨l,actualSameFormAlongLabelledLinearEquivs81 E h⟩
  · intro M _ _ l r hl hr
    exact C.unique M l r (actualSameFormAlongLabelledLinearEquivs81 (fun i => (E i).symm) hl)
      (actualSameFormAlongLabelledLinearEquivs81 (fun i => (E i).symm) hr)

#print axioms originalActualClassificationAlongSameMarkedColumns81
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay
end
