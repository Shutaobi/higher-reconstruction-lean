import HigherReconstruction.DiagonalBRTVBoundedQuotientOuterMergeTwo
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}
private abbrev ZN (C D : BoundedCoh R) (p : ℤ) := (block k K C 0 D p : Type (u+1))
private abbrev HeadN (q : ℤ) (i : OneIdx K) := ZN k K i.1.val B (q+1-i.2)
private abbrev TailN (n : ℕ) (i j : OneIdx K) :=
  ZN k K j.1.val i.1.val (i.2+1-j.2) ⊗[k] (block k K A n j.1.val j.2 : Type (u+1))
private abbrev MergeTargetN (n : ℕ) (q : ℤ) := (block k K A (n+1) B (q+1) : Type (u+1))
private theorem outerInN (q r p : ℤ) : q+1-r = (q+1-p)+1-(r+1-p) := by omega
private theorem outerOutN (q p : ℤ) : (q+1-p)+1 = (q+1)+1-p := by omega
private def shiftOuterN {C D : BoundedCoh R} {p q : ℤ} (e : p = q) :
    ZN k K C D p →ₗ[k] ZN k K C D q := by
  subst q
  exact LinearMap.id
private theorem shiftOuterN_up {C D : BoundedCoh R} {p q : ℤ} (e : p = q)
    (g : Homogeneous C D p) :
    shiftOuterN k K e (ULift.up g) = ULift.up (regrade e g) := by
  subst q
  rfl
private def mergePairOuterN (q : ℤ) (i j : OneIdx K) :
    (HeadN k K (B:=B) q i ⊗[k] ZN k K j.1.val i.1.val (i.2+1-j.2)) →ₗ[k]
      ZN k K j.1.val B ((q+1)+1-j.2) :=
  (shiftOuterN k K (outerOutN q j.2)).comp
    ((TensorProduct.lift (mergePair k K (A:=j.1.val) (B:=B) i.1.val
        (q+1-j.2) (i.2+1-j.2))).comp
      (TensorProduct.map (shiftOuterN k K (outerInN q i.2 j.2)) LinearMap.id))
private theorem mergePair_up_N (X : BoundedCoh R) (q p : ℤ)
    {C D : BoundedCoh R} (g : Homogeneous X D (q+1-p)) (f : Homogeneous C X p) :
    mergePair k K X q p (ULift.up g) (ULift.up f) =
      ULift.up (regrade (show p+(q+1-p) = q+1 by omega) (compose g f)) := rfl
private theorem mergePairOuterN_read (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (h : Homogeneous j.1.val i.1.val (i.2+1-j.2)) :
    mergePairOuterN k K q i j (ULift.up g ⊗ₜ[k] ULift.up h) =
      ULift.up (regrade
        (show (i.2+1-j.2)+(q+1-i.2) = (q+1)+1-j.2 by omega) (compose g h)) := by
  simp only [mergePairOuterN, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, shiftOuterN_up, TensorProduct.lift.tmul, mergePair_up_N]
  rw [compose_regrade_outer_word, regrade_regrade_word, regrade_regrade_word]
private def mergeOuterSelectedN (n : ℕ) (q : ℤ) (i j : OneIdx K) :
    (HeadN k K (B:=B) q i ⊗[k] TailN k K (A:=A) n i j) →ₗ[k]
      MergeTargetN k K (A:=A) (B:=B) n q :=
  degreeSign k (q+1-i.2) •
    (layerIn k K (A:=A) (B:=B) n (q+1) j).comp
      ((TensorProduct.map (mergePairOuterN k K (B:=B) q i j) LinearMap.id).comp
        (TensorProduct.assoc k (HeadN k K (B:=B) q i)
          (ZN k K j.1.val i.1.val (i.2+1-j.2))
          (block k K A n j.1.val j.2 : Type (u+1))).symm.toLinearMap)
private theorem mergeOuterSelectedN_read (n : ℕ) (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (v : (block k K A n j.1.val j.2 : Type (u+1))) :
    mergeOuterSelectedN k K n q i j (ULift.up g ⊗ₜ[k] (ULift.up h ⊗ₜ[k] v)) =
      degreeSign k (q+1-i.2) • layerIn k K (A:=A) (B:=B) n (q+1) j
        (ULift.up (regrade
          (show (i.2+1-j.2)+(q+1-i.2) = (q+1)+1-j.2 by omega) (compose g h)) ⊗ₜ[k] v) := by
  calc
    _ = degreeSign k (q+1-i.2) • layerIn k K (A:=A) (B:=B) n (q+1) j
        (mergePairOuterN k K q i j (ULift.up g ⊗ₜ[k] ULift.up h) ⊗ₜ[k] v) := by
      simp only [mergeOuterSelectedN, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply]
    _ = _ := congrArg (fun z : ZN k K j.1.val B ((q+1)+1-j.2) =>
      degreeSign k (q+1-i.2) • layerIn k K (A:=A) (B:=B) n (q+1) j (z ⊗ₜ[k] v))
        (mergePairOuterN_read k K q i j g h)

private def mergeOuterTailN (n : ℕ) (q : ℤ) (i : OneIdx K) :
    (block k K A (n+1) i.1.val i.2 : Type (u+1)) →ₗ[k]
      HeadN k K (B:=B) q i →ₗ[k] MergeTargetN k K (A:=A) (B:=B) n q := by
  classical
  exact DirectSum.toModule k (OneIdx K) _
    (fun j => (TensorProduct.curry (mergeOuterSelectedN k K (A:=A) (B:=B) n q i j)).flip)
private def mergeOuterSliceN (n : ℕ) (q : ℤ) (i : OneIdx K) :
    (HeadN k K (B:=B) q i ⊗[k] (block k K A (n+1) i.1.val i.2 : Type (u+1))) →ₗ[k]
      MergeTargetN k K (A:=A) (B:=B) n q :=
  TensorProduct.lift (mergeOuterTailN k K (A:=A) (B:=B) n q i).flip

def outerMergeN (n : ℕ) (q : ℤ) :
    (block k K A (n+2) B q : Type (u+1)) →ₗ[k] MergeTargetN k K (A:=A) (B:=B) n q := by
  classical
  exact DirectSum.toModule k (OneIdx K) _ (mergeOuterSliceN k K (A:=A) (B:=B) n q)

private theorem mergeOuterTailN_read (n : ℕ) (q : ℤ) (i j : OneIdx K)
    (w : TailN k K (A:=A) n i j) :
    mergeOuterTailN k K (B:=B) n q i (layerIn k K (A:=A) (B:=i.1.val) n i.2 j w) =
      (TensorProduct.curry (mergeOuterSelectedN k K (A:=A) (B:=B) n q i j)).flip w := by
  classical
  exact DirectSum.toModule_lof (R:=k) (M:=TailN k K (A:=A) n i)
    (φ:=fun j => (TensorProduct.curry (mergeOuterSelectedN k K (A:=A) (B:=B) n q i j)).flip) j w
private theorem outerMergeN_read_nest (n : ℕ) (q : ℤ) (i j : OneIdx K)
    (x : HeadN k K (B:=B) q i) (w : TailN k K (A:=A) n i j) :
    outerMergeN k K n q (layerIn k K (A:=A) (B:=B) (n+1) q i
      (x ⊗ₜ[k] layerIn k K (A:=A) (B:=i.1.val) n i.2 j w)) =
      mergeOuterSelectedN k K n q i j (x ⊗ₜ[k] w) := by
  classical
  calc
    _ = mergeOuterSliceN k K n q i (x ⊗ₜ[k] layerIn k K (A:=A) (B:=i.1.val) n i.2 j w) :=
      DirectSum.toModule_lof (R:=k)
        (M:=fun a => HeadN k K (B:=B) q a ⊗[k] (block k K A (n+1) a.1.val a.2 : Type (u+1)))
        (φ:=mergeOuterSliceN k K (A:=A) (B:=B) n q) i _
    _ = mergeOuterTailN k K n q i (layerIn k K (A:=A) (B:=i.1.val) n i.2 j w) x := by
      exact TensorProduct.lift.tmul (f':=(mergeOuterTailN k K (A:=A) (B:=B) n q i).flip) x _
    _ = _ := by
      rw [mergeOuterTailN_read]
      exact TensorProduct.curry_apply (mergeOuterSelectedN k K n q i j) x w

theorem outerMergeN_read (n : ℕ) (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (v : (block k K A n j.1.val j.2 : Type (u+1))) :
    outerMergeN k K n q (layerIn k K (A:=A) (B:=B) (n+1) q i
      (ULift.up g ⊗ₜ[k] layerIn k K (A:=A) (B:=i.1.val) n i.2 j (ULift.up h ⊗ₜ[k] v))) =
      degreeSign k (q+1-i.2) • layerIn k K (A:=A) (B:=B) n (q+1) j
        (ULift.up (regrade
          (show (i.2+1-j.2)+(q+1-i.2) = (q+1)+1-j.2 by omega) (compose g h)) ⊗ₜ[k] v) :=
  (outerMergeN_read_nest k K n q i j (ULift.up g) (ULift.up h ⊗ₜ[k] v)).trans
    (mergeOuterSelectedN_read k K n q i j g h v)

theorem outerMergeN_zero (q : ℤ) :
    outerMergeN k K (A:=A) (B:=B) 0 q = outerMergeTwo k K q := by
  classical
  let F := outerMergeN k K (A:=A) (B:=B) 0 q
  let G := outerMergeTwo k K (A:=A) (B:=B) q
  change F = G
  apply DirectSum.linearMap_ext (R:=k)
    (M:=fun i : OneIdx K => HeadN k K (B:=B) q i ⊗[k]
      (block k K A 1 i.1.val i.2 : Type (u+1)))
  intro i
  apply TensorProduct.ext'
  intro x y
  let ins : (block k K A 1 i.1.val i.2 : Type (u+1)) →ₗ[k]
      (block k K A 2 B q : Type (u+1)) :=
    (layerIn k K (A:=A) (B:=B) 1 q i).comp (TensorProduct.mk k _ _ x)
  have ht : F.comp ins = G.comp ins := by
    apply DirectSum.linearMap_ext (R:=k) (M:=TailN k K (A:=A) 0 i)
    intro j
    apply TensorProduct.ext'
    intro a b
    cases x with
    | up g =>
      cases a with
      | up h =>
        cases b with
        | up f =>
          change outerMergeN k K 0 q (layerIn k K (A:=A) (B:=B) 1 q i (ULift.up g ⊗ₜ[k] onePure k K i.2 j h f)) =
            outerMergeTwo k K q (layerIn k K (A:=A) (B:=B) 1 q i (ULift.up g ⊗ₜ[k] onePure k K i.2 j h f))
          exact (outerMergeN_read k K (A:=A) (B:=B) 0 q i j g h (ULift.up f)).trans
            (outerMergeTwo_read k K (A:=A) (B:=B) q i j g h f).symm
  exact LinearMap.congr_fun ht y
#print axioms outerMergeN
#print axioms outerMergeN_read
#print axioms outerMergeN_zero
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
