import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalMul31

/-!
Uniqueness of the actual word evaluation among graded linear, strictly
multiplicative families with the same zero arrows and named epsilons.
No cohomology or quasi-fully-faithful condition is used.
-/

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
set_option maxHeartbeats 900000
set_option maxRecDepth 4300

variable (F : ∀ (A B : BoundedCoh R) (p : ℤ),
    Word k K A B p →ₗ[k] (T.hom (obj A) (obj B)).X p)
variable (hFzero : ∀ (A B : BoundedCoh R) (p : ℤ) (f : Homogeneous A B p),
    F A B p (zeroWord k K f) = G.onZero A B p (ULift.up f))
variable (hFeps : ∀ (A : BoundedCoh R) (h : K A),
    F A A (-1) (epsilonWord31 k K A h) = G.eps A h)
variable (hFmul : ∀ {A B C : BoundedCoh R} {p q n : ℤ} (e : p+q=n)
    (y : Word k K B C p) (x : Word k K A B q),
    F A C n (nativeWordTableM31 k K e y x) = T.m e (F B C p y) (F A B q x))

include hFzero hFeps hFmul

theorem wordTargetEval_unique_wordIn31 (hZeroMul : WordTargetZeroMul31 k K G)
    (hId : WordTargetIdLaw31 k K G)
    (n : ℕ) {A B : BoundedCoh R} (p : ℤ) (z : (block k K A n B p : Type (u+1))) :
    F A B p (wordIn k K n p z) = wordTargetEval31 k K G A B p (wordIn k K n p z) := by
  classical
  induction n generalizing A B p with
  | zero =>
    cases z with
    | up f => exact (hFzero A B p f).trans (wordTargetEval31_zeroWord k K G A B p f).symm
  | succ n ih =>
    let I := wordIn k K (A:=A) (B:=B) (n+1) p
    let L := (F A B p).comp I
    let N := (wordTargetEval31 k K G A B p).comp I
    have h : L = N := by
      apply DirectSum.linearMap_ext (R:=k)
        (M:=fun i : OneIdx K => (block k K i.1.val 0 B (p+1-i.2) : Type (u+1)) ⊗[k]
          (block k K A n i.1.val i.2 : Type (u+1)))
      intro i
      apply TensorProduct.ext'
      intro g v
      cases g with
      | up g =>
        let W := wordIn k K (A:=A) (B:=i.1.val) n i.2 v
        let E := epsilonWord31 k K i.1.val i.1.property
        let Z := zeroWord k K g
        let eI : (-1:ℤ)+i.2=i.2+(-1) := add_comm (-1) i.2
        let eO : (p+1-i.2)+(i.2+(-1))=p := by omega
        have hg : nativeWordTableM31 k K eO Z (nativeWordTableM31 k K eI E W) =
            wordIn k K (A:=A) (B:=B) (n+1) p (layerIn k K n p i (ULift.up g ⊗ₜ[k] v)) :=
          nativeTablePositiveAtLayer31 k K n p i g v
        change F A B p (wordIn k K (n+1) p (layerIn k K n p i (ULift.up g ⊗ₜ[k] v))) =
          wordTargetEval31 k K G A B p (wordIn k K (n+1) p (layerIn k K n p i (ULift.up g ⊗ₜ[k] v)))
        rw [← hg, hFmul eO Z, hFmul eI E,
          wordTargetEval_m31 k K G hZeroMul hId eO Z,
          wordTargetEval_m31 k K G hZeroMul hId eI E]
        have hz : F i.1.val B (p+1-i.2) Z =
            wordTargetEval31 k K G i.1.val B (p+1-i.2) Z :=
          (hFzero i.1.val B (p+1-i.2) g).trans
            (wordTargetEval31_zeroWord k K G i.1.val B (p+1-i.2) g).symm
        have he : F i.1.val i.1.val (-1) E =
            wordTargetEval31 k K G i.1.val i.1.val (-1) E :=
          (hFeps i.1.val i.1.property).trans
            (wordTargetEval_epsilon_actual31 k K G i.1.val i.1.property hId).symm
        have hw : F A i.1.val i.2 W = wordTargetEval31 k K G A i.1.val i.2 W :=
          ih i.2 v
        rw [hz, he, hw]
    exact LinearMap.congr_fun h z

theorem wordTargetEval_unique31 (hZeroMul : WordTargetZeroMul31 k K G)
    (hId : WordTargetIdLaw31 k K G) (A B : BoundedCoh R) (p : ℤ) :
    F A B p = wordTargetEval31 k K G A B p := by
  apply DirectSum.linearMap_ext (R:=k)
    (M:=fun n : ℕ => (block k K A n B p : Type (u+1)))
  intro n
  apply LinearMap.ext
  intro v
  exact wordTargetEval_unique_wordIn31 k K G F hFzero hFeps hFmul hZeroMul hId n p v

#print axioms wordTargetEval_unique_wordIn31
#print axioms wordTargetEval_unique31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
