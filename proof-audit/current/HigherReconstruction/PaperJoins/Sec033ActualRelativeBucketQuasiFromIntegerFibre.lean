import HigherReconstruction.PaperJoins.Sec033ActualRelativeWordCollapseBarEquations
import HigherReconstruction.PaperJoins.Sec033ActualRelativeHomogeneousFibrePeriodShift
import HigherReconstruction.HHBarElevQuasi

/-! Relative folding of the exact integer homogeneous unary comparison.
Each original integer fibre is isomorphic to the corresponding
q-residue parity bucket. The actual unary maps commute, so the genuine
integer lift/detection transfers, not a new assumed quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped Classical
variable {k A B : Type*} [Field k]
set_option maxHeartbeats 1250000
set_option maxRecDepth 3000

def relativeBucketEquiv33 (d : Bool) (g : A→ℤ) (n : ℤ) :
    Fiber k (wt d g) n ≃ₗ[k] Bucket k false (relativeBaseGrade33 d g) n :=
  (relativeFrameFiberEquiv33 d g n).trans (fiberEquiv k false (relativeBaseGrade33 d g) n)

def relativeUnaryProjection33 (d : Bool) : Letters k (A×ℤ) →ₗ[k] Letters k (RelativeBaseLabel33 d A) :=
  forget.comp (relativeFrameLinear33 d).toLinearMap

theorem relativeBucketEquiv_value33 (d : Bool) (g : A→ℤ) (n : ℤ)
    (x : Fiber k (wt d g) n) :
    (relativeBucketEquiv33 d g n x).val = relativeUnaryProjection33 d x.val := rfl

theorem relativeUnaryProjection_comm33 (d : Bool) (g : A→ℤ) (h : B→ℤ) (p : ℤ)
    (f : List (A×ℤ)→Letters k (B×ℤ))
    (hb : RelativePeriodArray33 (factor d) f)
    (hg : ∀ w b,b∈(f w).support → wt d h b=degree (wt d g) w+p)
    (x : Letters k (A×ℤ)) :
    relativeUnaryProjection33 d (unary f x) =
      unary (relativeFoldArray33 d f) (relativeUnaryProjection33 d x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a r =>
    rw [show Finsupp.single a r=r • Finsupp.single a (1:k) by simp]
    simp only [map_smul,unary_single,relativeUnaryProjection33,LinearMap.comp_apply,
      LinearEquiv.coe_coe,relativeFrameLinear_single33,forget_single]
    apply congrArg (r • ·)
    exact relativeFold_read33 d g h p f hb hg [a]

private theorem relativeProjection_injectiveFiber33 (d : Bool) (g : A→ℤ) (n : ℤ)
    {x y : Letters k (A×ℤ)} (hx : x∈Fiber k (wt d g) n) (hy : y∈Fiber k (wt d g) n)
    (h : relativeUnaryProjection33 d x=relativeUnaryProjection33 d y) : x=y := by
  exact congrArg Subtype.val ((relativeBucketEquiv33 d g n).injective
    (Subtype.ext h : relativeBucketEquiv33 d g n ⟨x,hx⟩=relativeBucketEquiv33 d g n ⟨y,hy⟩))

private theorem relativeProjection_liftBucket33 (d : Bool) (g : A→ℤ) (n : ℤ)
    {x : Letters k (RelativeBaseLabel33 d A)}
    (hx : x∈Bucket k false (relativeBaseGrade33 d g) n) :
    ∃ y∈Fiber k (wt d g) n,relativeUnaryProjection33 d y=x := by
  let z := (relativeBucketEquiv33 d g n).symm ⟨x,hx⟩
  exact ⟨z.val,z.property,congrArg Subtype.val ((relativeBucketEquiv33 d g n).apply_symm_apply ⟨x,hx⟩)⟩

structure RelativeBucketQuasi33 (g : A→ℤ) (h : B→ℤ)
    (f : List A→Letters k B) (r : List B→Letters k B) (n : ℤ) : Prop where
  closed : ∀ x∈Bucket k false g n,unary r (unary f x)=0
  reflect : ∀ x∈Bucket k false g n, ∀ y∈Bucket k false h (n-1),unary f x=unary r y→x=0
  onto : ∀ y∈Bucket k false h n,unary r y=0→
    ∃ x∈Bucket k false g n,∃ z∈Bucket k false h (n-1),unary f x=y+unary r z

/-- Transfer exact integer LevelQuasi to a concrete parity bucket. The
degree-one closure of the original differential is stated explicitly
and is already supplied by the actual raw native grading. -/
theorem relativeBucketQuasi_of_actual33 (d : Bool) (g : A→ℤ) (h : B→ℤ)
    (f : List (A×ℤ)→Letters k (B×ℤ)) (r : List (B×ℤ)→Letters k (B×ℤ))
    (fb : RelativePeriodArray33 (factor d) f) (rb : RelativePeriodArray33 (factor d) r)
    (fg : ∀ w b,b∈(f w).support → wt d h b=degree (wt d g) w+0)
    (rg : ∀ w b,b∈(r w).support → wt d h b=degree (wt d h) w+1)
    (rgrade : ∀ n (x : Letters k (B×ℤ)),x∈Fiber k (wt d h) n→
      unary r x∈Fiber k (wt d h) (n+1))
    (n : ℤ) (q : LevelQuasi (wt d g) (wt d h) f r n) :
    RelativeBucketQuasi33 (relativeBaseGrade33 d g) (relativeBaseGrade33 d h)
      (relativeFoldArray33 d f) (relativeFoldArray33 d r) n := by
  have Fc := relativeUnaryProjection_comm33 d g h 0 f fb fg
  have Rc := relativeUnaryProjection_comm33 d h h 1 r rb rg
  constructor
  · intro x hx
    obtain ⟨v,hv,ev⟩ := relativeProjection_liftBucket33 d g n hx
    rw [←ev,←Fc,←Rc,(q.toCycle v hv).2,map_zero]
  · intro x hx y hy eq
    obtain ⟨v,hv,ev⟩ := relativeProjection_liftBucket33 d g n hx
    obtain ⟨w,hw,ew⟩ := relativeProjection_liftBucket33 d h (n-1) hy
    have h₁ := (q.toCycle v hv).1
    have h₂ := rgrade (n-1) w hw
    rw [sub_add_cancel] at h₂
    rw [←ev,←ew,←Fc,←Rc] at eq
    have V := q.reflect v hv w hw (relativeProjection_injectiveFiber33 d h n h₁ h₂ eq)
    rw [←ev,V,map_zero]
  · intro y hy hcy
    obtain ⟨v,hv,ev⟩ := relativeProjection_liftBucket33 d h n hy
    rw [←ev,←Rc] at hcy
    have hz : unary r v=0 := relativeProjection_injectiveFiber33 d h (n+1)
      (rgrade n v hv) (Submodule.zero_mem _) (by rw [hcy,map_zero])
    obtain ⟨x,hx,z,hz',eq⟩ := q.onto v hv hz
    refine ⟨relativeUnaryProjection33 d x,?_,relativeUnaryProjection33 d z,?_,?_⟩
    · exact (relativeBucketEquiv33 d g n ⟨x,hx⟩).property
    · exact (relativeBucketEquiv33 d h (n-1) ⟨z,hz'⟩).property
    · rw [←Fc,←Rc,←ev,←map_add,eq]

#print axioms relativeUnaryProjection_comm33
#print axioms relativeBucketQuasi_of_actual33
end HigherReconstruction.Characteristic.Unfold
