import HigherReconstruction.PaperJoins.Sec043OriginalZeroFixedTaylor
import HigherReconstruction.PaperJoins.Sec043OriginalZeroPairZigzag
import HigherReconstruction.HHRebaseComparisons

/-! Acyclic branch of manuscript Theorem 4.3. No nonzero unit basis vector
is smuggled into the minimal model on the zero vector space. The comparison
matrix has literally empty simple-pair index, so any two rank readings on
that index give the same comparison (in particular the given Ext ranks).
The bimodule heads are the actual two radical quotients, with restriction
on BOTH sides of the target. On a zero graded cohomology space the sole
scalar action agrees with multiplication on all classes. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive.Rebase
universe u
variable {k : Type u} [Field k]

private def soleZeroAction43 (S V : Type u) [Semiring S] [AddCommMonoid V] (hV : Subsingleton V) :
    Module S V where
  smul _ _ := 0
  one_smul _ := hV.elim _ _
  mul_smul _ _ _ := hV.elim _ _
  smul_zero _ := hV.elim _ _
  smul_add _ _ _ := hV.elim _ _
  add_smul _ _ _ := hV.elim _ _
  zero_smul _ := hV.elim _ _

private theorem zeroQuot43 {S V : Type u} [Ring S] [AddCommGroup V] [Module S V]
    (N : Submodule S V) (h : Subsingleton V) : Subsingleton (V ⧸ N) := by
  constructor
  intro x y
  obtain ⟨v,rfl⟩ := N.mkQ_surjective x
  obtain ⟨w,rfl⟩ := N.mkQ_surjective y
  exact congrArg N.mkQ (h.elim v w)

def zeroOriginalHeadComparison43 (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (hx : Subsingleton (H X.D 0)) (i : ℤ) : Prop :=
  letI := soleZeroAction43 (Env k (X.Trunc 0)) (H X.D i) (originalZeroAllDegrees X hx i)
  letI := soleZeroAction43 (Env k (Y.Trunc 0)) (H Y.D i)
    (originalZeroAllDegrees Y (originalZeroAcross X Y θ hx) i)
  letI := restriction (env θ) (Head k (Y.Trunc 0) (H Y.D i))
  Nonempty (Head k (X.Trunc 0) (H X.D i) ≃ₗ[Env k (X.Trunc 0)]
    Head k (Y.Trunc 0) (H Y.D i))

private theorem zeroOriginalHeads43 (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (hx : Subsingleton (H X.D 0)) (i : ℤ) : zeroOriginalHeadComparison43 X Y θ hx i := by
  let hs := originalZeroAllDegrees X hx i
  let ht := originalZeroAllDegrees Y (originalZeroAcross X Y θ hx) i
  letI := soleZeroAction43 (Env k (X.Trunc 0)) (H X.D i) hs
  letI := soleZeroAction43 (Env k (Y.Trunc 0)) (H Y.D i) ht
  letI := restriction (env θ) (Head k (Y.Trunc 0) (H Y.D i))
  let ds := zeroQuot43 (bimRad k (X.Trunc 0) (H X.D i)) hs
  let dt := zeroQuot43 (bimRad k (Y.Trunc 0) (H Y.D i)) ht
  let l : Head k (X.Trunc 0) (H X.D i) →ₗ[Env k (X.Trunc 0)] Head k (Y.Trunc 0) (H Y.D i) := 0
  exact ⟨LinearEquiv.ofBijective l ⟨fun _ _ _ => ds.elim _ _, fun y => ⟨0,dt.elim _ y⟩⟩⟩

def zeroPrescribedExtension43 {I J : ℤ → Type u}
    (m : Arrays k (Sigma I) (Sigma I)) (n : Arrays k (Sigma J) (Sigma J)) (d : ℤ)
    (a : Arrays k (Cut.Index (cohomBarGrade I) (1-d)) (Cut.Index (cohomBarGrade J) (1-d))) : Prop :=
  ∃ (f : Arrays k (Sigma I) (Sigma J)) (g : Arrays k (Sigma J) (Sigma I)),
    f = 0 ∧ g = 0 ∧
    (insertionBar (cohomBarGrade J) n).comp (expand f) =
      (expand f).comp (insertionBar (cohomBarGrade I) m) ∧
    (insertionBar (cohomBarGrade I) m).comp (expand g) =
      (expand g).comp (insertionBar (cohomBarGrade J) n) ∧
    (expand g).comp (expand f) = LinearMap.id ∧ (expand f).comp (expand g) = LinearMap.id ∧
    (expand (Cut.down k (cohomBarGrade J) (1-d))).comp (expand f) =
      (expand a).comp (expand (Cut.down k (cohomBarGrade I) (1-d)))

theorem paperZeroFixedPostnikovAndDg43 (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (hx : Subsingleton (H X.D 0)) {I J : ℤ → Type u}
    (bX : ∀ i, Module.Basis (I i) k (H X.D i)) (bY : ∀ i, Module.Basis (J i) k (H Y.D i))
    (m : Arrays k (Sigma I) (Sigma I)) (n : Arrays k (Sigma J) (Sigma J)) (d : ℤ)
    (f : Arrays k (Cut.Index (cohomBarGrade I) (1-d)) (Cut.Index (cohomBarGrade J) (1-d)))
    (rankX rankY : Pair k (X.Trunc 0) → ℕ) :
    let ex := zeroPrescribedExtension43 m n d f
    let mx := ∀ i, rankX i = rankY i
    let top := zeroOriginalHeadComparison43 X Y θ hx (1-d)
    (ex ↔ mx) ∧ (mx ↔ top) ∧ (top ↔ ex) ∧
    (∃ z : Zigzag X.D Y.D, ∀ a, baseLabel Y (z.equiv 0 a) = θ (baseLabel X a)) := by
  have e := (originalZeroFixedTaylor X Y θ (originalGoodZeroCarrier X hx) bX bY m n d f).2
  have mtx (i : Pair k (X.Trunc 0)) : rankX i = rankY i := by
    exact ((originalZeroNoSimpleRight X hx i.1.carrier) i.1.simple).elim
  have h := zeroOriginalHeads43 X Y θ hx (1-d)
  exact ⟨⟨fun _ => mtx,fun _ => e⟩,⟨fun _ => h,fun _ => mtx⟩,
    ⟨fun _ => e,fun _ => h⟩,originalZeroZigzag X Y θ hx,originalZeroZigzag_mark X Y θ hx⟩

#print axioms paperZeroFixedPostnikovAndDg43
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end