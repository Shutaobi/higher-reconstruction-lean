import HigherReconstruction.PaperJoins.Sec081ActualBasicNonstructuralCornersFiniteIndecompNonfree
import HigherReconstruction.PaperJoins.Sec081ActualCentralD5PhysicalDualSectionCornerDepthTwo

/-! The SAME central physical projectors on actual Γ(V₀) yield the original
central columns, classified by the central ordinary D5 classification.
No independent free/nonfree profile, depth, or McKay permutation is required. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open Edge Disk GenericDoubleRoot Singular Affine Cech BalancedModel
open FiniteQuotient FiniteQuotient.Standard Fibre.McKay Summands
open FiniteQuotient.Recognition.Periodic
attribute [local instance] Disk.Ordered.scalars local_ring noeth Fibre.MF.scalars central_local
universe u
local notation "V₅" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Moment.V

variable {K : Type u} [Field K] [CharZero K]
variable {N W : Type u} [AddCommGroup N] [Module (centralRing K) N]
  [AddCommGroup W] [Module (centralRing K) W] [Module.Finite (centralRing K) W]

/-- Supply the native A_i family by the actual ranges of the six projectors
on the exact Γ(V₀). The marked free vector and functional are those provided
by the SAME actual endomorphism action. -/
theorem originalActualCentralClassificationFromOwnPhysicalMarkedEnds81
    (E : W ≃ₗ[(centralRing K)] Module.Dual (centralRing K) N)
    (e : Option V₅ → Module.End (centralRing K) W) (basic : Basic e)
    (χ : Option V₅ → (Module.End (centralRing K) W →+* K))
    (read : ∀ i j, χ i (e j)=if i=j then 1 else 0)
    (u0 : W) (l0 : W→ₗ[(centralRing K)](centralRing K)) (lu : l0 u0=1)
    (mark0 : ∀ w : W, e none w=l0 w • u0)
    (S : V₅→Type u) [∀ i,AddCommGroup (S i)] [∀ i,Module (centralRing K) (S i)]
    (std : Classification (centralRing K) S) :
    Classification (centralRing K) (fun i => LinearMap.range (e (some i))) := by
  classical
  let P (i : Option V₅) := LinearMap.range (e i)
  let inc (i : Option V₅) : P i→ₗ[(centralRing K)]W := (P i).subtype
  let pr (i : Option V₅) : W→ₗ[(centralRing K)]P i := (e i).rangeRestrict
  have idemp (i : Option V₅) (w : W) : e i (e i w)=e i w :=
    DFunLike.congr_fun (basic.1 i).1 w
  have ons (i : Option V₅) (w : P i) : e i w.val=w.val := by
    obtain ⟨v,hv⟩ := w.property
    rw [←hv,idemp]
  have spl (i : Option V₅) : (pr i).comp (inc i)=LinearMap.id := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact ons i w
  have eqe (i : Option V₅) : (inc i).comp (pr i)=e i := rfl
  have bas : Basic (fun i => (inc i).comp (pr i)) :=
    (funext eqe).symm ▸ basic
  have rd (i j : Option V₅) : χ i ((inc j).comp (pr j))=if i=j then 1 else 0 := by
    rw [eqe,read]
  have eu : e none u0=u0 := by rw [mark0,lu,one_smul]
  let F : (centralRing K)→ₗ[(centralRing K)]P none :=
    (LinearMap.toSpanSingleton (centralRing K) W u0).codRestrict (P none) (fun a => ⟨a • u0,by
      change e none (a • u0)=a • u0
      rw [map_smul,eu]⟩)
  let G : P none→ₗ[(centralRing K)](centralRing K) := l0.comp (inc none)
  have fg : F.comp G=LinearMap.id := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change l0 w.val • u0=w.val
    rw [←mark0]
    exact ons none w
  have gf : G.comp F=LinearMap.id := by
    apply LinearMap.ext
    intro a
    change l0 (a • u0)=a
    rw [map_smul,lu,smul_eq_mul,mul_one]
  let eq0 : (centralRing K)≃ₗ[(centralRing K)]P none := LinearEquiv.ofLinear F G fg gf
  have ft (i : V₅) : Module.Finite (centralRing K) (P (some i)) ∧
      (¬ Module.Free (centralRing K) (P (some i))) ∧ NoSplit22 (centralRing K) (P (some i)) :=
    actualPhysicalBasicFiniteNonfreeNoSplit81 (R:=centralRing K) (W:=W)
      (fun j : Option V₅ => ↥(P j)) inc pr spl bas none eq0 (some i) (by simp)
  have dep (i : V₅) : Depth.AtLeast (centralRing K) (P (some i)) 2 := by
    letI := (ft i).1
    haveI : Nontrivial (P (some i)) := by
      by_contra! h
      apply (basic.1 (some i)).2.1
      apply LinearMap.ext
      intro w
      change e (some i) w=0
      have p : (pr (some i) w : P (some i))=0 := Subsingleton.elim _ _
      exact congrArg Subtype.val p
    exact actualCentralPhysicalCornerDepthTwo81 E (inc (some i)) (pr (some i)) (spl (some i))
  exact classifyOriginalCorners22 (fun j : Option V₅ => ↥(P j)) inc pr spl χ rd (fun i => (ft i).1) dep
    (fun i => (ft i).2.1) (fun i => (ft i).2.2) S std

#print axioms originalActualCentralClassificationFromOwnPhysicalMarkedEnds81
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
end
