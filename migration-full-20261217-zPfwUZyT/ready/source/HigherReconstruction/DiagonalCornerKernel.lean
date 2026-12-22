import HigherReconstruction.DiagonalCornerTests
import HigherReconstruction.DiagonalPairData

/-!
# The mixed-point augmentation kernel is I·Hom plus the creation images

Full-word compression detects the selected coefficient. Strip one
operator at a time using the mixed CAR. For the right steps we test on
the homogeneous basis of the probe, so that parity is exactly the
integer sign and not an unverified scalar simplification.
-/

namespace HigherReconstruction.DiagonalPoint
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal DiagonalWeights DiagonalMixed DiagonalCurved
open DiagonalExterior DiagonalRect DiagonalResidue ExteriorFiniteBasis
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
    {F : MvPowerSeries I (Periodic k)} {b : I → MvPowerSeries I (Periodic k)}
    (hb : Splits F b)
variable [DecidableEq I]
    {M : Type (max u v)} [AddCommGroup M] [Module (S k I) M]
    [Module (Coeff k I) M] [IsScalarTower (Coeff k I) (S k I) M]
    (U : Object (Coeff k I) (S k I) M (period * put (difference F)))

abbrev spaces (n : ℤ) (s : List (I ⊕ I)) := (system hb U).W Finset.univ n s

omit [IsScalarTower (Coeff k I) (S k I) M] in
theorem system_apply (i : I ⊕ I) (n : ℤ) (z : (hom U (pair hb)).X (n+1)) (x : M) :
    ((system hb U).H i n z).val x = create i (z.val x) := rfl

omit [IsScalarTower (Coeff k I) (S k I) M] in
theorem vanish (n : ℤ) (s : List (I ⊕ I)) (z : (hom U (pair hb)).X n)
    (hz : z ∈ spaces hb U n s) (x : M) : read hb (z.val x) = 0 := by
  induction s generalizing z with
  | nil => exact test_annihilates (pairFrame hb) n z hz (corner I) x
  | cons i s ih =>
    obtain ⟨y,hy⟩ := ((system hb U).cons_iff _ _ _ _ _).mp hz
    have he := ih _ hy
    change read hb (z.val x - create i (y.val x)) = 0 at he
    rwa [map_sub,read_create,sub_zero] at he

variable (a : Frame U)

set_option maxHeartbeats 480000 in
theorem right_steps (t : List I)
    (ht : (t.map (Sum.inr : I → I ⊕ I)).Nodup) :
    ∀ n (z : (hom U (pair hb)).X n),
      (∀ j, Gone hb (z.val (a.b j) * op (Coeff k I) t)) →
      z ∈ spaces hb U n (t.map Sum.inr) := by
  induction t with
  | nil =>
    intro n z hz
    apply (test_kernel a (pairFrame hb) _ _).mpr
    intro i x
    have he : (test (pairFrame hb) i).comp z.val = 0 := by
      apply a.b.ext
      intro j
      have hj := hz j
      rw [op_nil,mul_one] at hj
      exact hj i
    exact DFunLike.congr_fun he x
  | cons i t ih =>
    rw [List.map_cons] at ht
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp ht
    intro n
    rw [show n=n-1+1 by omega]
    intro z hz
    apply (system hb U).strip _ (n-1) _ _ hi
    apply ih ht
    intro j
    have hj : a.b j ∈ U.part (-a.w j) := by
      rw [a.grade]
      exact basis_mem _ _ _
    have hp : wt (-a.w j+(n-1+1)) (z.val (a.b j)) := z.property _ _ hj
    rw [system_apply,create,right_apply,parity_twist _ _ hp,mul_assoc,← op_cons]
    unfold twist
    split
    · exact hz j
    · exact (congrArg (Gone hb) (_root_.neg_mul (z.val (a.b j)) (op (Coeff k I) (i::t)))).mpr
        (gone_neg hb (hz j))

set_option maxHeartbeats 480000 in
theorem left_steps (s t : List I)
    (hs : (s.map Sum.inl ++ t.map (Sum.inr : I → I ⊕ I)).Nodup) :
    ∀ n (z : (hom U (pair hb)).X n),
      (∀ j, Gone hb (op (Coeff k I) s.reverse * z.val (a.b j) * op (Coeff k I) t)) →
      z ∈ spaces hb U n (s.map Sum.inl ++ t.map Sum.inr) := by
  induction s with
  | nil =>
    intro n z hz
    apply right_steps hb U a t hs n z
    intro j
    have he := hz j
    rwa [List.reverse_nil,op_nil,one_mul] at he
  | cons i s ih =>
    rw [List.map_cons,List.cons_append] at hs
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    intro n
    rw [show n=n-1+1 by omega]
    intro z hz
    apply (system hb U).strip _ (n-1) _ _ hi
    apply ih hs
    intro j
    rw [system_apply,create,left_apply]
    have he := hz j
    rwa [List.reverse_cons,op_append,op_cons,op_nil,mul_one,mul_assoc
      (op (Coeff k I) s.reverse) (wedge (e (Coeff k I) i))] at he

include a in
theorem kernel_iff (n : ℤ) (z : (hom U (pair hb)).X n) :
    z ∈ (system hb U).kernel (order I) n ↔ ∀ x, read hb (z.val x) = 0 := by
  rw [DiagonalCreation.Data.kernel,order_full]
  constructor
  · exact vanish hb U n (order I) z
  · intro hz
    apply left_steps hb U a (enumeration I).reverse (enumeration I) order_nodup n z
    intro j
    rw [List.reverse_reverse,op_full]
    exact corner_kills hb _ (hz _)

#print axioms right_steps
#print axioms left_steps
#print axioms kernel_iff
end
end HigherReconstruction.DiagonalPoint
