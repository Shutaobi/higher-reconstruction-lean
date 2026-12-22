import HigherReconstruction.MFMiddle
import HigherReconstruction.JQTransfer
import HigherReconstruction.HHBarGradedTotal

/-!
# One LH application supplies the original, nonpositive marked transfer

The DGSide on the h-adjunction does not use the auxiliary raw Hamel
basis of the comparison path. Change only that basis by an identity
edge. Then test cycle covers and boundary reflection on the entire
direct sum, not just on degree zero or on a product of homogeneous
complexes. In particular the zero-degree mark is still the original
projection, not an additional choice.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap COS
open HHBarMap.DGSide ContactDescent.Small
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5800

namespace Given
variable {k : Type} [Field k] {X : Live k}
  {R : Type} [Ring R] [Algebra k R] (B : HomBasis X.val) (p : Augmentation X.val R)

def chart (X : Live k) (B : HomBasis X.val) : Coordinates X where
  I := B.I
  b := B.b
  deg i := B.g i+1
  u := B.u₀
  un := B.unit
  degree_unit := (congrArg (· + 1) B.unitGrade).trans (by decide : (-1:ℤ)+1 = 0)
  wt := B.grade
  coeff := fun _ _ h => B.support h

theorem weight : (chart X B).w = B.g := by
  funext i
  exact add_sub_cancel_right _ _

theorem operation : (chart X B).raw = B.raw.m := by
  funext w
  apply B.ev.injective
  match w with
  | [] => rfl
  | [i] =>
    rw [B.unary,B.ev_single]
    exact (chart X B).raw_one i
  | [i,j] =>
    rw [B.binary,B.ev_single,B.ev_single,← weight B]
    exact (chart X B).raw_two i j
  | _::_::_::_ => rfl

theorem differential : (chart X B).differential = (B.model p).b := by
  rw [Coordinates.differential,weight,operation]
  rfl

theorem d_ev (x : Letters k B.I) :
    B.ev ((B.model p).d₁ x) = - X.val.d (B.ev x) := by
  rw [B.unary_d,LinearMap.neg_apply,map_neg,B.ev_d]

def sumCycles (X : Live k) : Total X →ₗ[k] X.val.T :=
  DFinsupp.lsum k (fun n => (Cy X n).subtype)

theorem single_sum (n : ℤ) (c : Cy X n) :
    sumCycles X (DFinsupp.single n c) = c.val := by
  rw [sumCycles,DFinsupp.lsum_single]
  rfl

theorem at_sum [DirectSum.Decomposition X.val.W] (n : ℤ) (c : Total X) :
    At.part X.val.W n (sumCycles X c) = (c n).val := by
  have q : (At.part X.val.W n).comp (sumCycles X) =
      (Cy X n).subtype.comp (DFinsupp.lapply n) := by
    apply DFinsupp.lhom_ext
    intro i z
    rw [LinearMap.comp_apply,single_sum,LinearMap.comp_apply]
    change At.part X.val.W n z.val = ((DFinsupp.single i z : Total X) n).val
    by_cases e : i = n
    · subst i
      rw [DFinsupp.single_eq_same,At.part_hit _ z.property.1]
    · rw [DFinsupp.single_eq_of_ne (Ne.symm e),At.part_miss _ z.property.1 e]
      rfl
  exact LinearMap.congr_fun q c

variable {Q : Frame X} (U : Up (chart X B) Q)

theorem evaluate (x : Letters k Q.I) :
    B.ev (unary U.f x) = sumCycles X (lift U.s Q x) := by
  rw [← U.lift_read,LinearMap.comp_apply]
  exact B.ev.apply_symm_apply _

theorem lift_at (n : ℤ) (a : COS.H X.val n) :
    lift U.s Q (Q.mark.symm (DFinsupp.single n a)) = DFinsupp.single n (U.s n a) := by
  rw [lift,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  apply DFinsupp.ext
  intro j
  change U.s j ((DFinsupp.single n a : Π₀ t, COS.H X.val t) j) = _
  by_cases e : j = n
  · subst j
    rw [DFinsupp.single_eq_same,DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne e,DFinsupp.single_eq_of_ne e,map_zero]

theorem homogeneous (n : ℤ) (v : Cy X n) :
    v.val ∈ LinearMap.range (B.ev.toLinearMap.comp (unary U.f)) ⊔
      LinearMap.range X.val.d := by
  let q := (At.boundaries X.val.W X.val.d n).mkQ
  have h : q (v - U.s n (q v)) = 0 := by rw [map_sub,U.mark,sub_self]
  obtain ⟨y,_,e⟩ := (At.zero_iff _).mp h
  refine Submodule.mem_sup.mpr ⟨_,⟨Q.mark.symm (DFinsupp.single n (q v)),rfl⟩,
    _,⟨y,rfl⟩,?_⟩
  have r := (evaluate B U (Q.mark.symm (DFinsupp.single n (q v)))).trans
    ((congrArg (sumCycles X) (lift_at B U n (q v))).trans (single_sum n _))
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,e]
  exact (congrArg (· + (v.val - (U.s n (q v)).val)) r).trans
    ((add_comm _ _).trans (sub_add_cancel _ _))

theorem quasi : HHBarMap.Quasi 0 (B.model p).d₁ (unary U.f) := by
  letI := X.val.valid.grading.chooseDecomposition
  have sh : ∀ n, ∀ a ∈ X.val.W n, X.val.d a ∈ X.val.W (n+1) :=
    fun _ _ h => X.val.valid.shift h
  constructor
  · intro x _ y eq
    suffices h : x = 0 from ⟨0,h⟩
    apply Q.mark.injective
    rw [map_zero]
    apply DFinsupp.ext
    intro n
    let c := lift U.s Q x
    have e : (c n).val = -X.val.d (At.part X.val.W (n-1) (B.ev y)) := by
      have r : sumCycles X c = -X.val.d (B.ev y) :=
        (evaluate B U x).symm.trans ((congrArg B.ev eq).trans (d_ev B p y))
      rw [← at_sum,At.part_d _ _ sh,r,map_neg]
    have h := (At.zero_iff (c n)).mpr
      ⟨-At.part X.val.W (n-1) (B.ev y),
        Submodule.neg_mem _ (At.part_mem _ _ _),(map_neg _ _).trans e.symm⟩
    exact (U.mark n (Q.mark x n)).symm.trans h
  · intro y hy
    have cy : X.val.d (B.ev y) = 0 := by
      apply neg_eq_zero.mp
      rw [← d_ev B p y,hy,map_zero]
    have h : B.ev y ∈ LinearMap.range (B.ev.toLinearMap.comp (unary U.f)) ⊔
        LinearMap.range X.val.d := by
      apply At.of_parts X.val.W
      intro n
      exact homogeneous B U n ⟨_,At.part_mem _ _ _,At.part_closed _ _ sh _ _ cy⟩
    obtain ⟨_,⟨x,rfl⟩,_,⟨a,rfl⟩,q⟩ := Submodule.mem_sup.mp h
    refine ⟨x,rfl,B.ev.symm (-a),B.ev.injective ?_⟩
    rw [map_add,d_ev,LinearEquiv.apply_symm_apply,map_neg,neg_neg]
    exact q

variable {P : Coordinates X} (T : Fibre P)

def bare : PeifferBar.NCCR.Bare (B.model p) where
  J := T.frame.I
  g := T.frame.wt
  unit := T.frame.unit
  m := T.m
  grade w _ := T.minimal.grade w
  unitGrade := T.unit.degree
  minimal := T.minimal.unary
  unitLeft := T.unit.left
  unitRight := T.unit.right
  unitHigher := T.unit.higher
  square := T.minimal.full
  f := (T.up.reindex (chart X B)).f
  weight := by
    have h := (T.up.reindex (chart X B)).grade
    rw [Given.weight] at h
    exact h
  strict := (T.up.reindex (chart X B)).strict
  commute := by
    have h := (T.up.reindex (chart X B)).chain
    rw [T.bar,differential B p] at h
    exact h.symm
  qi := by
    have h : unary T.m = 0 := by
      apply ext_letter
      intro i
      rw [unary_single,T.minimal.unary]; rfl
    rw [h]
    exact quasi B p (T.up.reindex (chart X B))

theorem same_raw : (chart X B).take.comp (expand (bare B p T).f) =
    P.take.comp (expand T.up.f) :=
  T.up.reindex_all (chart X B)

end Given
end HigherReconstruction.HHPrimitive.Anchor.Local
end

noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open HHPrimitive HHPrimitive.COS Anchor Anchor.Local NativeMiddle
open PeifferLinear PeifferBridge TwoTerm Adjoined
set_option maxRecDepth 6200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 175000
variable {k Λ : Type} [Field k] [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)
  [Nontrivial W.words.fragment.H0]

def live : Live k := ⟨full W,by
  let u := (fullH0 W).symm
  exact ⟨⟨u 0,u 1,fun e => zero_ne_one (u.injective e)⟩⟩⟩

/-- The argument supplied to the chosen-point comparison is used
at this actual live dg algebra. No model or augmented input in the
reverse direction enters the construction. -/
def answered (a : ∀ X : Live k, LHAt X (chosenBasis X)) : Input W :=
  Given.bare (X:=live W) (Adjoined.basis W) (Adjoined.augmentation W)
    ((specified k a) (live W)).fibre

theorem answered_H0 (a : ∀ X : Live k, LHAt X (chosenBasis X))
    (x : (answered W a).model.zeroLetters) :
    fullH0 W (Input.unaryZero W (answered W a) x) =
      (answered W a).model.zeroCoordinates x :=
  Input.marking W (answered W a) x

end HigherReconstruction.PeifferBar.NCCR
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.HHPrimitive.Anchor.Local.Given.chart
#print axioms HigherReconstruction.HHPrimitive.Anchor.Local.Given.weight
#print axioms HigherReconstruction.HHPrimitive.Anchor.Local.Given.operation
#print axioms HigherReconstruction.HHPrimitive.Anchor.Local.Given.differential
#print axioms HigherReconstruction.HHPrimitive.Anchor.Local.Given.d_ev
#print axioms HigherReconstruction.HHPrimitive.Anchor.Local.Given.sumCycles
#print axioms HigherReconstruction.HHPrimitive.Anchor.Local.Given.single_sum
#print axioms HigherReconstruction.HHPrimitive.Anchor.Local.Given.at_sum
#print axioms HigherReconstruction.HHPrimitive.Anchor.Local.Given.evaluate
#print axioms HigherReconstruction.HHPrimitive.Anchor.Local.Given.lift_at
#print axioms HigherReconstruction.HHPrimitive.Anchor.Local.Given.homogeneous
#print axioms HigherReconstruction.HHPrimitive.Anchor.Local.Given.quasi
#print axioms HigherReconstruction.HHPrimitive.Anchor.Local.Given.bare
#print axioms HigherReconstruction.HHPrimitive.Anchor.Local.Given.same_raw
#print axioms HigherReconstruction.PeifferBar.NCCR.live
#print axioms HigherReconstruction.PeifferBar.NCCR.answered
#print axioms HigherReconstruction.PeifferBar.NCCR.answered_H0
