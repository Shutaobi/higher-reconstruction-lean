import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalPostGood31

/-! Multiplicativity of the recursively given target evaluation in
all lengths. The proof uses the checked positive-generator identity,
the two actual left generator laws, and finite-support linear ext. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct
open BoundedCoh
open PointRecovery.Morita (Table)
universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w}
variable {T : Table.{u,v,w} k O} {obj : BoundedCoh R → O}
variable (G : WordTargetGen31 k K T obj)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem nativeTablePositiveAtLayer31 {A B : BoundedCoh R}
    (n : ℕ) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    nativeWordTableM31 k K (show (q+1-i.2)+(i.2+(-1))=q by omega) (zeroWord k K g)
      (nativeWordTableM31 k K (add_comm (-1) i.2) (epsilonWord31 k K i.1.val i.1.property)
        (wordIn k K n i.2 v)) =
    wordIn k K (n+1) q (layerIn k K n q i (ULift.up g ⊗ₜ[k] v)) := by
  rw [nativeWordTableM31_apply,nativeWordTableM31_apply]
  exact nativeWordPositiveGenerator31_at_layer k K n q i g v

theorem wordTargetPostGood_wordIn31 (hg : WordTargetZeroMul31 k K G) (hId : WordTargetIdLaw31 k K G)
    (n : ℕ) {B C : BoundedCoh R} (p : ℤ) (y : (block k K B n C p : Type (u+1))) :
    WordTargetPostGood31 k K G (wordIn k K n p y) := by
  classical
  induction n generalizing B C p with
  | zero =>
    cases y with
    | up g => exact wordTargetPostGood_zeroWord31 k K G hg g
  | succ n ih =>
    intro A q t e x
    let I := wordIn k K (A:=B) (B:=C) (n+1) p
    let L := (wordTargetEval31 k K G A C t).comp
      (((nativeWordTableM31 k K e).flip x).comp I)
    let M := ((T.m e).flip (wordTargetEval31 k K G A B q x)).comp
      ((wordTargetEval31 k K G B C p).comp I)
    have h : L = M := by
      apply DirectSum.linearMap_ext (R:=k)
        (M:=fun i : OneIdx K => (block k K i.1.val 0 C (p+1-i.2) : Type (u+1)) ⊗[k]
          (block k K B n i.1.val i.2 : Type (u+1)))
      intro i
      apply TensorProduct.ext'
      intro g v
      cases g with
      | up g =>
        have hv : WordTargetPostGood31 k K G (wordIn k K n i.2 v) := ih i.2 v
        have he := wordTargetPostGood_epsilon31 k K G hId i.1.val i.1.property
        have hm := wordTargetPostGood_comp31 k K G (add_comm (-1) i.2)
          (epsilonWord31 k K i.1.val i.1.property) (wordIn k K n i.2 v) he hv
        have hz := wordTargetPostGood_zeroWord31 k K G hg g
        have hp := wordTargetPostGood_comp31 k K G (show (p+1-i.2)+(i.2+(-1))=p by omega)
          (zeroWord k K g)
          (nativeWordTableM31 k K (add_comm (-1) i.2) (epsilonWord31 k K i.1.val i.1.property)
            (wordIn k K n i.2 v)) hz hm
        rw [nativeTablePositiveAtLayer31 k K n p i g v] at hp
        exact hp A q t e x
    exact LinearMap.congr_fun h y

theorem wordTargetPostGood_all31 (hg : WordTargetZeroMul31 k K G) (hId : WordTargetIdLaw31 k K G)
    {B C : BoundedCoh R} {p : ℤ} (y : Word k K B C p) :
    WordTargetPostGood31 k K G y := by
  intro A q t e x
  let L := (wordTargetEval31 k K G A C t).comp ((nativeWordTableM31 k K e).flip x)
  let M := ((T.m e).flip (wordTargetEval31 k K G A B q x)).comp (wordTargetEval31 k K G B C p)
  have h : L = M := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun n : ℕ => (block k K B n C p : Type (u+1)))
    intro n
    apply LinearMap.ext
    intro z
    exact wordTargetPostGood_wordIn31 k K G hg hId n p z A q t e x
  exact LinearMap.congr_fun h y

theorem wordTargetEval_m31 (hg : WordTargetZeroMul31 k K G) (hId : WordTargetIdLaw31 k K G)
    {A B C : BoundedCoh R} {p q n : ℤ} (e : p+q=n)
    (y : Word k K B C p) (x : Word k K A B q) :
    wordTargetEval31 k K G A C n (nativeWordTableM31 k K e y x) =
      T.m e (wordTargetEval31 k K G B C p y) (wordTargetEval31 k K G A B q x) :=
  wordTargetPostGood_all31 k K G hg hId y A q n e x

#print axioms nativeTablePositiveAtLayer31
#print axioms wordTargetPostGood_wordIn31
#print axioms wordTargetPostGood_all31
#print axioms wordTargetEval_m31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
