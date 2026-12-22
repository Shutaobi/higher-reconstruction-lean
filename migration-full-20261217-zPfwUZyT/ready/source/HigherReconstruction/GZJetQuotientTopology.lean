
import HigherReconstruction.GZJetQuotientLift
noncomputable section
namespace HigherReconstruction.PCDual.GZ.JetQuotient
open PCTensor Topology Filter
open scoped Classical
universe u
variable {k S : Type u} [Field k] (length : S → ℕ) (L : Submodule k (S → k))

def sourceTopology (k S : Type u) [Field k] : TopologicalSpace (S → k) :=
  pointTopology (fun x s => x s)

def quotientTopology : TopologicalSpace ((S → k) ⧸ L) :=
  TopologicalSpace.coinduced L.mkQ (sourceTopology k S)

def limitTopology : TopologicalSpace (Limit length L) :=
  pointTopology (fun x : Limit length L => x.val)

theorem rep_congr (x y : Limit length L) (n : ℕ) (h : x.val n = y.val n) :
    (rep length L x n).val = (rep length L y n).val := by
  induction n with
  | zero =>
    change Classical.choose ((L.map (cut length 0)).mkQ_surjective (x.val 0)) =
      Classical.choose ((L.map (cut length 0)).mkQ_surjective (y.val 0))
    rw [h]
  | succ n ih =>
    have h' : x.val n = y.val n := (x.property n).symm.trans
      ((congrArg (stageMap length L (Nat.le_succ n)) h).trans (y.property n))
    have hrep := ih h'
    unfold rep
    dsimp only
    congr 1
    rw [h,hrep]

theorem representative_continuous :
    @Continuous _ _ (limitTopology length L) (sourceTopology k S) (representative length L) := by
  apply point_factor
  intro s
  let n := length s
  let g : Stage length L n → k := fun z =>
    if h : ∃ y : Limit length L, y.val n = z then representative length L h.choose s else 0
  refine ⟨n,g,?_⟩
  intro y
  have h : ∃ y' : Limit length L, y'.val n = y.val n := ⟨y,rfl⟩
  rw [show g (y.val n) = representative length L h.choose s from dif_pos h]
  exact congrFun (rep_congr length L y h.choose n h.choose_spec.symm) ⟨s,le_rfl⟩

theorem source_is_pi :
    sourceTopology k S = @Pi.topologicalSpace S (fun _ => k) (fun _ => ⊥) := by
  unfold sourceTopology pointTopology
  exact @induced_id (S → k) (@Pi.topologicalSpace S (fun _ => k) (fun _ => ⊥))

theorem cut_continuous (n : ℕ) [Finite (Short length n)] :
    @Continuous _ _ (sourceTopology k S) ⊥ (cut (k:=k) length n) := by
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := discreteTopology_bot _
  have HC : Continuous (cut (k:=k) length n) := continuous_pi fun s => continuous_apply s.val
  have H : @Continuous _ _ (sourceTopology k S) inferInstance (cut (k:=k) length n) :=
    (source_is_pi (S:=S) (k:=k)).symm ▸ HC
  rwa [show (inferInstance : TopologicalSpace (Jet length k n)) = ⊥ from DiscreteTopology.eq_bot] at H

theorem mkQ_quotient :
    @IsQuotientMap _ _ (sourceTopology k S) (quotientTopology L) L.mkQ := by
  letI : TopologicalSpace (S → k) := sourceTopology k S
  letI : TopologicalSpace ((S → k) ⧸ L) := quotientTopology L
  exact ⟨L.mkQ_surjective,rfl⟩

theorem compare_continuous (finite : ∀ n, Finite (Short length n)) :
    @Continuous _ _ (quotientTopology L) (limitTopology length L) (compare length L) := by
  letI : TopologicalSpace (S → k) := sourceTopology k S
  letI : TopologicalSpace ((S → k) ⧸ L) := quotientTopology L
  letI : TopologicalSpace (Limit length L) := limitTopology length L
  apply (mkQ_quotient L).continuous_iff.mpr
  apply continuous_point (fun x : Limit length L => x.val)
  intro n
  letI : Finite (Short length n) := finite n
  letI : TopologicalSpace (Jet length k n) := ⊥
  letI : TopologicalSpace (Stage length L n) := ⊥
  letI : DiscreteTopology (Jet length k n) := discreteTopology_bot _
  exact (continuous_of_discreteTopology (f := (L.map (cut length n)).mkQ)).comp
    (cut_continuous (k:=k) length n)

theorem closed_reflect (closed : @IsClosed _ (sourceTopology k S) (L : Set (S → k)))
    (x : S → k) (h : ∀ n, cut length n x ∈ L.map (cut length n)) : x ∈ L := by
  letI : TopologicalSpace k := ⊥
  have hc : @IsClosed (S → k) inferInstance (L : Set (S → k)) := (source_is_pi (S:=S) (k:=k)) ▸ closed
  change x ∈ (L : Set (S → k))
  rw [← hc.closure_eq]
  apply mem_closure_iff_nhds.mpr
  intro U hU
  rw [nhds_pi,Filter.mem_pi'] at hU
  obtain ⟨f,t,ht,sub⟩ := hU
  let n := f.sup length
  obtain ⟨z,hz,eq⟩ := h n
  refine ⟨z, sub ?_, hz⟩
  intro i hi
  change i ∈ f at hi
  have e := congrFun eq (⟨i,Finset.le_sup (f:=length) hi⟩ : Short length n)
  change z i = x i at e
  rw [e]
  exact mem_of_mem_nhds (ht i)

theorem compare_injective (closed : @IsClosed _ (sourceTopology k S) (L : Set (S → k))) :
    Function.Injective (compare length L) := by
  have H (w : (S → k) ⧸ L) (hw : compare length L w = 0) : w = 0 := by
    obtain ⟨z,rfl⟩ := L.mkQ_surjective w
    apply (Submodule.Quotient.mk_eq_zero L).mpr
    apply closed_reflect length L closed z
    intro n
    have e := congrArg (fun y : Limit length L => y.val n) hw
    exact (Submodule.Quotient.mk_eq_zero _).mp e
  intro x y e
  exact sub_eq_zero.mp (H (x-y) (by rw [map_sub,e,sub_self]))

def compareEquiv (closed : @IsClosed _ (sourceTopology k S) (L : Set (S → k))) :
    ((S → k) ⧸ L) ≃ₗ[k] Limit length L :=
  LinearEquiv.ofBijective (compare length L) ⟨compare_injective length L closed,compare_surj length L⟩

def compareHomeomorph (finite : ∀ n, Finite (Short length n))
    (closed : @IsClosed _ (sourceTopology k S) (L : Set (S → k))) :
    @Homeomorph ((S → k) ⧸ L) (Limit length L) (quotientTopology L) (limitTopology length L) := by
  letI : TopologicalSpace (S → k) := sourceTopology k S
  letI : TopologicalSpace ((S → k) ⧸ L) := quotientTopology L
  letI : TopologicalSpace (Limit length L) := limitTopology length L
  refine ⟨(compareEquiv length L closed).toEquiv,compare_continuous length L finite,?_⟩
  change Continuous ((compareEquiv length L closed).symm : Limit length L → ((S → k) ⧸ L))
  have h : ((compareEquiv length L closed).symm : Limit length L → ((S → k) ⧸ L)) =
      L.mkQ ∘ representative length L := by
    funext y
    apply (compareEquiv length L closed).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (representative_class length L y).symm
  rw [h]
  exact (mkQ_quotient L).continuous.comp (representative_continuous length L)

#print axioms compare_injective
#print axioms compareHomeomorph
end HigherReconstruction.PCDual.GZ.JetQuotient

