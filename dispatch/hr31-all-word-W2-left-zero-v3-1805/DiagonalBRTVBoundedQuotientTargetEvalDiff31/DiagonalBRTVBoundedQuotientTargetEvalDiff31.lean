import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalMul31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalDZero31

/-! The target evaluation commutes with the original differential in
all lengths. This uses the supplied generator d equations, the true
name-preserving epsilon, and actual multiplicativity of evaluation. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct
open BoundedCoh
open PointRecovery.Morita (Table)
open DiagonalTower (Chain)
universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w}
variable {T : Table.{u,v,w} k O} {obj : BoundedCoh R → O}
variable (G : WordTargetGen31 k K T obj)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def WordTargetEpsDiff31 : Prop :=
  ∀ (X : BoundedCoh R) (hX : K X),
    (T.hom (obj X) (obj X)).d (-1) (G.eps X hX) =
      (show (T.hom (obj X) (obj X)).X ((-1:ℤ)+1) from T.id (obj X))

def WordTargetDGood31 {A B : BoundedCoh R} {p : ℤ} (x : Word k K A B p) : Prop :=
  (T.hom (obj A) (obj B)).d p (wordTargetEval31 k K G A B p x) =
    wordTargetEval31 k K G A B (p+1) (wordD31 k K p x)

theorem wordTargetEval_twist31 {A B : BoundedCoh R} (p q : ℤ) (x : Word k K A B q) :
    wordTargetEval31 k K G A B q (DiagonalWeights.twist p x) =
      DiagonalWeights.twist p (wordTargetEval31 k K G A B q x) := by
  by_cases h : p % 2 = 0
  · simp only [DiagonalWeights.twist,h,if_true]
  · simp only [DiagonalWeights.twist,h,if_false,map_neg]

theorem wordTargetDGood_epsilon31 (hId : WordTargetIdLaw31 k K G)
    (hE : WordTargetEpsDiff31 k K G) (X : BoundedCoh R) (hX : K X) :
    WordTargetDGood31 k K G (epsilonWord31 k K X hX) := by
  unfold WordTargetDGood31
  rw [wordTargetEval_epsilon_actual31 k K G X hX hId,epsilonWord31_d_identity,
    wordTargetEval31_zeroWord]
  exact (hE X hX).trans (hId X).symm

theorem wordTargetDGood_comp31 (hMul : WordTargetZeroMul31 k K G)
    (hId : WordTargetIdLaw31 k K G)
    {A B C : BoundedCoh R} {p q n : ℤ} (e : p+q=n)
    (y : Word k K B C p) (x : Word k K A B q)
    (hy : WordTargetDGood31 k K G y) (hx : WordTargetDGood31 k K G x) :
    WordTargetDGood31 k K G (nativeWordTableM31 k K e y x) := by
  unfold WordTargetDGood31 at hy hx ⊢
  rw [wordTargetEval_m31 k K G hMul hId e y x,T.leibniz,hy,hx,
    nativeWordTableM31_leibniz,map_add,wordTargetEval_twist31,
    wordTargetEval_m31 k K G hMul hId,wordTargetEval_m31 k K G hMul hId]

theorem wordTargetDGood_wordIn31 (hZero : WordTargetZeroComm31 k K G)
    (hId : WordTargetIdLaw31 k K G) (hMul : WordTargetZeroMul31 k K G)
    (hE : WordTargetEpsDiff31 k K G)
    (n : ℕ) {A B : BoundedCoh R} (p : ℤ) (x : (block k K A n B p : Type (u+1))) :
    WordTargetDGood31 k K G (wordIn k K n p x) := by
  classical
  induction n generalizing A B p with
  | zero => exact wordTargetEval31_d_wordIn_zero k K G hZero A B p x
  | succ n ih =>
    let I := wordIn k K (A:=A) (B:=B) (n+1) p
    let L := ((T.hom (obj A) (obj B)).d p).comp ((wordTargetEval31 k K G A B p).comp I)
    let N := (wordTargetEval31 k K G A B (p+1)).comp ((wordD31 k K p).comp I)
    have h : L = N := by
      apply DirectSum.linearMap_ext (R:=k)
        (M:=fun i : OneIdx K => (block k K i.1.val 0 B (p+1-i.2) : Type (u+1)) ⊗[k]
          (block k K A n i.1.val i.2 : Type (u+1)))
      intro i
      apply TensorProduct.ext'
      intro g v
      cases g with
      | up g =>
        have hv : WordTargetDGood31 k K G (wordIn k K n i.2 v) := ih i.2 v
        have he := wordTargetDGood_epsilon31 k K G hId hE i.1.val i.1.property
        have hm := wordTargetDGood_comp31 k K G hMul hId (add_comm (-1) i.2)
          (epsilonWord31 k K i.1.val i.1.property) (wordIn k K n i.2 v) he hv
        have hz : WordTargetDGood31 k K G (zeroWord k K g) :=
          wordTargetEval31_d_zeroWord k K G hZero i.1.val B (p+1-i.2) g
        have hp := wordTargetDGood_comp31 k K G hMul hId (show (p+1-i.2)+(i.2+(-1))=p by omega)
          (zeroWord k K g)
          (nativeWordTableM31 k K (add_comm (-1) i.2) (epsilonWord31 k K i.1.val i.1.property)
            (wordIn k K n i.2 v)) hz hm
        rw [nativeTablePositiveAtLayer31 k K n p i g v] at hp
        exact hp
    exact LinearMap.congr_fun h x

theorem wordTargetEval_d31 (hZero : WordTargetZeroComm31 k K G)
    (hId : WordTargetIdLaw31 k K G) (hMul : WordTargetZeroMul31 k K G)
    (hE : WordTargetEpsDiff31 k K G)
    {A B : BoundedCoh R} (p : ℤ) (x : Word k K A B p) :
    (T.hom (obj A) (obj B)).d p (wordTargetEval31 k K G A B p x) =
      wordTargetEval31 k K G A B (p+1) (wordD31 k K p x) := by
  let L := ((T.hom (obj A) (obj B)).d p).comp (wordTargetEval31 k K G A B p)
  let N := (wordTargetEval31 k K G A B (p+1)).comp (wordD31 k K p)
  have h : L = N := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun n : ℕ => (block k K A n B p : Type (u+1)))
    intro n
    apply LinearMap.ext
    intro z
    exact wordTargetDGood_wordIn31 k K G hZero hId hMul hE n p z
  exact LinearMap.congr_fun h x

-- The existing Chain bundles complexes in the same Hom universe.
-- The pointwise differentiation theorem above did not need this restriction.
variable {T₁ : Table.{u,u+1,w} k O} {obj₁ : BoundedCoh R → O}

def wordTargetChain31 (G₁ : WordTargetGen31 k K T₁ obj₁)
    (hZero : WordTargetZeroComm31 k K G₁)
    (hId : WordTargetIdLaw31 k K G₁) (hMul : WordTargetZeroMul31 k K G₁)
    (hE : WordTargetEpsDiff31 k K G₁) (A B : BoundedCoh R) :
    Chain ((nativeWordTable31 k K).hom A B) (T₁.hom (obj₁ A) (obj₁ B)) where
  app := wordTargetEval31 k K G₁ A B
  comm p x := wordTargetEval_d31 k K G₁ hZero hId hMul hE p x

#print axioms wordTargetDGood_epsilon31
#print axioms wordTargetDGood_comp31
#print axioms wordTargetEval_d31
#print axioms wordTargetChain31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
