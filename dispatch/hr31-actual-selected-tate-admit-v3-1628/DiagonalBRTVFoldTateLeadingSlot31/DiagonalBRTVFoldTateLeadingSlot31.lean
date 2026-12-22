import HigherReconstruction.DiagonalBRTVPointReducedExteriorExact31

/-! One genuine low Tate leading-slot elimination. At each step the
correction is supported in the allowed source rows, kills the selected
lowest slot, and creates no lower slot. The exceptional cases use the
actual Koszul insertion, not a discarded differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary DiagonalExterior DiagonalWeights
open DiagonalMixed ExteriorFiniteBasis PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {b : I → P k I}

def PointTateRowsAt31 (n : ℤ) (z : Leg I → R) : Prop :=
  (∀ i, -n < len I i → z i=0) ∧ (∀ i, len I i%2≠n%2 → z i=0)

def PointTateRowsLower31 (l : ℤ) (z : Leg I → R) : Prop :=
  ∀ i, len I i < l → z i=0

def pointTateRowMask31 (n : ℤ) (i : Leg I) : Prop :=
  n≤0 ∧ len I i≤-n ∧ len I i%2=n%2

def pointTateRowD31 (n : ℤ) (x : Leg I → R) (i : Leg I) : R := by
  classical
  exact if pointTateRowMask31 n i then
    pointExteriorC31 s x i + pointExteriorA31 s b x i else 0

theorem pointTateRowD31_read (n : ℤ) (x : Leg I → R) (i : Leg I) :
    pointTateRowD31 (b:=b) s n x i =
      (by
      classical
      exact if pointTateRowMask31 n i then
        pointExteriorC31 s x i + pointExteriorA31 s b x i else 0) := by
  classical
  rfl

theorem pointTateRowD31_rows (n : ℤ) (x : Leg I → R) :
    PointTateRowsAt31 n (pointTateRowD31 (b:=b) s n x) := by
  classical
  exact ⟨fun i hi => by rw [pointTateRowD31_read, if_neg (fun h => (not_le_of_gt hi) h.2.1)],
    fun i hi => by rw [pointTateRowD31_read, if_neg (fun h => hi h.2.2)]⟩

theorem pointTateRowsAt31_zero (n : ℤ) : PointTateRowsAt31 n (0 : Leg I → R) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem pointTateRowsAt31_add (n : ℤ) (x y : Leg I → R)
    (hx : PointTateRowsAt31 n x) (hy : PointTateRowsAt31 n y) :
    PointTateRowsAt31 n (x+y) := by
  exact ⟨fun i h => by rw [Pi.add_apply,hx.1 i h,hy.1 i h,add_zero],
    fun i h => by rw [Pi.add_apply,hx.2 i h,hy.2 i h,add_zero]⟩

theorem pointTateRowsAt31_sub (n : ℤ) (x y : Leg I → R)
    (hx : PointTateRowsAt31 n x) (hy : PointTateRowsAt31 n y) :
    PointTateRowsAt31 n (x-y) := by
  exact ⟨fun i h => by rw [Pi.sub_apply,hx.1 i h,hy.1 i h,sub_self],
    fun i h => by rw [Pi.sub_apply,hx.2 i h,hy.2 i h,sub_self]⟩

theorem pointTateRowD31_zero (n : ℤ) : pointTateRowD31 (b:=b) s n (0 : Leg I → R) = 0 := by
  classical
  funext i
  rw [pointTateRowD31_read,pointExteriorC31_zero,pointExteriorA31_zero,Pi.zero_apply,add_zero]
  split <;> rfl

theorem pointTateRowD31_add (n : ℤ) (x y : Leg I → R) :
    pointTateRowD31 (b:=b) s n (x+y) =
      pointTateRowD31 (b:=b) s n x + pointTateRowD31 (b:=b) s n y := by
  classical
  funext i
  have hc := pointExteriorC31_add s x y
  have ha := pointExteriorA31_add s b x y
  by_cases hm : pointTateRowMask31 n i
  · simp only [Pi.add_apply, pointTateRowD31_read, if_pos hm, hc, ha]
    ac_rfl
  · simp only [Pi.add_apply, pointTateRowD31_read, if_neg hm, add_zero]

private theorem pointExteriorC31_neg_local (x : Leg I → R) :
    pointExteriorC31 s (-x) = -pointExteriorC31 s x := by
  funext i
  simp only [pointExteriorC31, pointKoszulReducedMatrix31, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem pointExteriorA31_neg_local (x : Leg I → R) :
    pointExteriorA31 s b (-x) = -pointExteriorA31 s b x := by
  funext i
  simp only [pointExteriorA31, pointKoszulReducedMatrix31, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem pointTateRowD31_sub (n : ℤ) (x y : Leg I → R) :
    pointTateRowD31 (b:=b) s n (x-y) =
      pointTateRowD31 (b:=b) s n x - pointTateRowD31 (b:=b) s n y := by
  classical
  simp only [sub_eq_add_neg, pointTateRowD31_add]
  apply congrArg (fun h => pointTateRowD31 (b:=b) s n x + h)
  funext i
  by_cases hm : pointTateRowMask31 n i
  · simp only [Pi.neg_apply, pointTateRowD31_read, if_pos hm, pointExteriorC31_neg_local,
      pointExteriorA31_neg_local, neg_add]
  · simp only [Pi.neg_apply, pointTateRowD31_read, if_neg hm, neg_zero]

private theorem pointExteriorWeight31_nonneg (m : ℕ) (i : Idx m) : 0≤weight m i := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    change Idx m ⊕ Idx m at i
    rcases i with i | i
    · exact ih i
    · change 0≤weight m i+1
      have hi := ih i
      omega

theorem pointExteriorLen31_nonneg (i : Leg I) : 0≤len I i :=
  pointExteriorWeight31_nonneg (Fintype.card I) i

private theorem pointTateRowsAt31_of_slot (n l : ℤ) (w : Leg I → R) (hw : PointExteriorSupport31 l w)
    (hW : l≤-n) (hP : l%2=n%2) : PointTateRowsAt31 n w := by
  exact ⟨fun i hi => hw i (by omega),fun i hi => hw i (by intro h; exact hi (by omega))⟩

private theorem pointTateRowD31_remove_bottom (n l : ℤ) (hn : n<0) (hl : l≤-n) (hp : l%2=n%2)
    (v y : Leg I → R) (hv : PointTateRowsLower31 l v)
    (hy : ∀ i, len I i≤l → pointExteriorC31 s y i + pointExteriorA31 s b y i =
      pointExteriorMask31 l v i) :
    PointTateRowsLower31 (l+1) (v-pointTateRowD31 (b:=b) s n y) := by
  classical
  intro i hi
  rw [Pi.sub_apply, pointTateRowD31_read]
  by_cases hm : pointTateRowMask31 n i
  · rw [if_pos hm, hy i (by omega)]
    by_cases he : len I i=l
    · rw [pointExteriorMask31, if_pos he, sub_self]
    · rw [pointExteriorMask31, if_neg he, sub_zero]
      exact hv i (by omega)
  · rw [if_neg hm, sub_zero]
    have hneq : len I i≠l := by
      intro he
      exact hm ⟨hn.le,by omega,by omega⟩
    exact hv i (by omega)

private theorem pointTateRowD31_bottom_is_pure_cycle (n l : ℤ) (hn : n<0)
    (hL : l≤-n) (hp : l%2=n%2) (v : Leg I → R) (hv : PointTateRowsLower31 l v)
    (hd : pointTateRowD31 (b:=b) s (n+1) v=0) :
    pointExteriorC31 s (pointExteriorMask31 l v) = 0 := by
  classical
  funext i
  by_cases hi : len I i=l-1
  · have hc := congrFun hd i
    change pointTateRowD31 (b:=b) s (n+1) v i=0 at hc
    have hm : pointTateRowMask31 (n+1) i := ⟨by omega,by omega,by omega⟩
    rw [pointTateRowD31_read, if_pos hm, pointExteriorC31_at s v i,
      show len I i+1=l by omega, pointExteriorA31_at s b v i,
      pointExteriorMask31_zero_of (len I i-1) v (fun j hj => hv j (by omega)),
      pointExteriorA31_zero, Pi.zero_apply, add_zero] at hc
    exact hc
  · exact pointExteriorC31_support s l _ (pointExteriorMask31_support l v) i hi

private theorem pointTateRowD31_zero_slot_detect (n : ℤ) (hn : n<0) (hp : n%2=0)
    (v : Leg I → R) (hd : pointTateRowD31 (b:=b) s (n+1) v=0) :
    pointExteriorC31 s (-pointExteriorMask31 2 v) = pointExteriorA31 s b (pointExteriorMask31 0 v) := by
  classical
  rw [pointExteriorC31_neg_local]
  funext i
  by_cases hi : len I i=1
  · have hc := congrFun hd i
    change pointTateRowD31 (b:=b) s (n+1) v i=0 at hc
    have hm : pointTateRowMask31 (n+1) i := ⟨by omega,by omega,by omega⟩
    rw [pointTateRowD31_read, if_pos hm, pointExteriorC31_at s v i,
      show len I i+1=2 by omega, pointExteriorA31_at s b v i,
      show len I i-1=0 by omega] at hc
    change -pointExteriorC31 s (pointExteriorMask31 2 v) i = _
    exact neg_eq_iff_add_eq_zero.mpr hc
  · rw [Pi.neg_apply,
      pointExteriorC31_support s 2 _ (pointExteriorMask31_support 2 v) i (by omega),
      pointExteriorA31_support s b 0 _ (pointExteriorMask31_support 0 v) i (by omega),neg_zero]

theorem pointTateRowD31_erase_slot (hb : Splits F b) (hF : F ≠ 0) (n l : ℤ) (hn : n<0)
    (hl₀ : 0≤l) (hl : l≤-n) (hp : l%2=n%2) (v : Leg I → R)
    (hv : PointTateRowsLower31 l v) (hd : pointTateRowD31 (b:=b) s (n+1) v=0) :
    ∃ y : Leg I → R, PointTateRowsAt31 (n-1) y ∧
      PointTateRowsLower31 (l+1) (v-pointTateRowD31 (b:=b) s n y) := by
  by_cases h0 : l=0
  · subst l
    have hw : PointExteriorSupport31 2 (-pointExteriorMask31 2 v) := by
      intro i hi
      rw [Pi.neg_apply,pointExteriorMask31_support 2 v i hi,neg_zero]
    obtain ⟨y,hy,hyD⟩ := pointExteriorA31_detect31 s b hb hF (pointExteriorMask31 0 v)
      (-pointExteriorMask31 2 v) (pointExteriorMask31_support 0 v) hw
      (pointTateRowD31_zero_slot_detect s n hn (by omega) v hd)
    refine ⟨y,pointTateRowsAt31_of_slot (n-1) 1 y hy (by omega) (by omega),?_⟩
    apply pointTateRowD31_remove_bottom s n 0 hn hl hp v y hv
    intro i hi
    rw [pointExteriorA31_support s b 1 y hy i (by omega),add_zero,hyD]
  · have hcycle := pointTateRowD31_bottom_is_pure_cycle s n l hn hl hp v hv hd
    by_cases h1 : l=1
    · subst l
      obtain ⟨y,t,hy,ht,hEq⟩ := pointExteriorC31_exact_slot_one31 s b hb (pointExteriorMask31 1 v)
        (pointExteriorMask31_support 1 v) hcycle
      have hL : PointTateRowsAt31 (n-1) (y+t) :=
        pointTateRowsAt31_add (n-1) y t
          (pointTateRowsAt31_of_slot (n-1) 2 y hy (by omega) (by omega))
          (pointTateRowsAt31_of_slot (n-1) 0 t ht (by omega) (by omega))
      refine ⟨y+t,hL,?_⟩
      apply pointTateRowD31_remove_bottom s n 1 hn hl hp v (y+t) hv
      intro i hi
      have hnI := pointExteriorLen31_nonneg i
      have hC : pointExteriorC31 s t i=0 := pointExteriorC31_support s 0 t ht i (by omega)
      have hA : pointExteriorA31 s b y i=0 := pointExteriorA31_support s b 2 y hy i (by omega)
      rw [pointExteriorC31_add,pointExteriorA31_add,Pi.add_apply,Pi.add_apply,hC,hA,add_zero,zero_add]
      exact congrFun hEq i
    · have hslot : PointExteriorSupport31 (-((-l-1)+1)) (pointExteriorMask31 l v) := by
        rw [show -((-l-1)+1)=l by omega]
        exact pointExteriorMask31_support l v
      obtain ⟨y,hy,hyD⟩ := pointExteriorC31_exact_high31 s (-l-1) (by omega) hF
        (pointExteriorMask31 l v) hslot hcycle
      rw [show -(-l-1)=l+1 by omega] at hy
      refine ⟨y,pointTateRowsAt31_of_slot (n-1) (l+1) y hy (by omega) (by omega),?_⟩
      apply pointTateRowD31_remove_bottom s n l hn hl hp v y hv
      intro i hi
      rw [pointExteriorA31_support s b (l+1) y hy i (by omega),add_zero,hyD]

#print axioms pointTateRowD31_rows
#print axioms pointTateRowD31_add
#print axioms pointTateRowD31_sub
#print axioms pointTateRowD31_bottom_is_pure_cycle
#print axioms pointTateRowD31_zero_slot_detect
#print axioms pointTateRowD31_erase_slot
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
