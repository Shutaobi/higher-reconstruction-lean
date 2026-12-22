import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeLocalN
import HigherReconstruction.DiagonalMoritaTable

/-!
Literal evaluation of the existing finite dg-quotient words in a given
target dg table. This file proves the graded generator readbacks only.
It does not assert the differential or multiplication compatibility,
nor pick contractions in an independently specified target.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct
open BoundedCoh
open PointRecovery.Morita (Table)

universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w}

/-- Given generator images, not a comparison on the full word complex. -/
structure WordTargetGen31 (T : Table.{u,v,w} k O) (obj : BoundedCoh R → O) where
  onZero : ∀ (A B : BoundedCoh R) (q : ℤ),
    (block k K A 0 B q : Type (u+1)) →ₗ[k] (T.hom (obj A) (obj B)).X q
  eps : ∀ X : BoundedCoh R, K X → (T.hom (obj X) (obj X)).X (-1)

abbrev WordTargetTail31 (T : Table.{u,v,w} k O) (obj : BoundedCoh R → O)
    (A : BoundedCoh R) (n : ℕ) :=
  ∀ (B : BoundedCoh R) (q : ℤ),
    (block k K A n B q : Type (u+1)) →ₗ[k] (T.hom (obj A) (obj B)).X q

variable {T : Table.{u,v,w} k O} {obj : BoundedCoh R → O}
variable (G : WordTargetGen31 k K T obj)

private def wordTargetPrefix31 (A B : BoundedCoh R) (n : ℕ)
    (E : WordTargetTail31 k K T obj A n) (q : ℤ) (i : OneIdx K) :
    ((block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
      (block k K A n i.1.val i.2 : Type (u+1))) →ₗ[k] (T.hom (obj A) (obj B)).X q := by
  let t := (T.m (a:=obj A) (b:=obj i.1.val) (c:=obj i.1.val)
    (show (-1:ℤ)+i.2 = i.2-1 by omega) (G.eps i.1.val i.1.property)).comp (E i.1.val i.2)
  let F := G.onZero i.1.val B (q+1-i.2)
  let M := T.m (a:=obj A) (b:=obj i.1.val) (c:=obj B)
    (show (q+1-i.2)+(i.2-1) = q by omega)
  let L : (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) →ₗ[k]
      (block k K A n i.1.val i.2 : Type (u+1)) →ₗ[k] (T.hom (obj A) (obj B)).X q :=
    { toFun := fun x => (M (F x)).comp t
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro v
        change M (F (x + y)) (t v) = M (F x) (t v) + M (F y) (t v)
        rw [map_add F x y, map_add M (F x) (F y), LinearMap.add_apply]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro v
        change M (F (c • x)) (t v) = c • M (F x) (t v)
        rw [map_smul F c x, map_smul M c (F x), LinearMap.smul_apply] }
  exact TensorProduct.lift L

private theorem wordTargetPrefix31_tmul (A B : BoundedCoh R) (n : ℕ)
    (E : WordTargetTail31 k K T obj A n) (q : ℤ) (i : OneIdx K)
    (x : (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    wordTargetPrefix31 k K G A B n E q i (x ⊗ₜ[k] v) =
      T.m (a:=obj A) (b:=obj i.1.val) (c:=obj B)
        (show (q+1-i.2)+(i.2-1) = q by omega) (G.onZero i.1.val B (q+1-i.2) x)
        (T.m (a:=obj A) (b:=obj i.1.val) (c:=obj i.1.val)
          (show (-1:ℤ)+i.2 = i.2-1 by omega) (G.eps i.1.val i.1.property) (E i.1.val i.2 v)) := by
  rw [wordTargetPrefix31, TensorProduct.lift.tmul]
  exact rfl

def wordTargetBlockEval31 (A : BoundedCoh R) (n : ℕ) : WordTargetTail31 k K T obj A n :=
  Nat.rec (motive := fun m => WordTargetTail31 k K T obj A m)
    (G.onZero A)
    (fun m E B q => by
      classical
      exact DirectSum.toModule k (OneIdx K) _ (wordTargetPrefix31 k K G A B m E q)) n

theorem wordTargetBlockEval31_layerIn (A B : BoundedCoh R) (n : ℕ) (q : ℤ) (i : OneIdx K)
    (x : (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    wordTargetBlockEval31 k K G A (n+1) B q (layerIn k K (A:=A) (B:=B) n q i (x ⊗ₜ[k] v)) =
      T.m (a:=obj A) (b:=obj i.1.val) (c:=obj B)
        (show (q+1-i.2)+(i.2-1) = q by omega) (G.onZero i.1.val B (q+1-i.2) x)
        (T.m (a:=obj A) (b:=obj i.1.val) (c:=obj i.1.val)
          (show (-1:ℤ)+i.2 = i.2-1 by omega) (G.eps i.1.val i.1.property)
          (wordTargetBlockEval31 k K G A n i.1.val i.2 v)) := by
  classical
  calc
    _ = wordTargetPrefix31 k K G A B n (wordTargetBlockEval31 k K G A n) q i (x ⊗ₜ[k] v) :=
      DirectSum.toModule_lof (R:=k)
        (M:=fun i : OneIdx K => (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
          (block k K A n i.1.val i.2 : Type (u+1)))
        (φ:=wordTargetPrefix31 k K G A B n (wordTargetBlockEval31 k K G A n) q) i (x ⊗ₜ[k] v)
    _ = _ := wordTargetPrefix31_tmul k K G A B n (wordTargetBlockEval31 k K G A n) q i x v

def wordTargetEval31 (A B : BoundedCoh R) (q : ℤ) :
    Word k K A B q →ₗ[k] (T.hom (obj A) (obj B)).X q :=
  DirectSum.toModule k ℕ _ (fun n => wordTargetBlockEval31 k K G A n B q)

theorem wordTargetEval31_wordIn (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (z : (block k K A n B q : Type (u+1))) :
    wordTargetEval31 k K G A B q (wordIn k K n q z) =
      wordTargetBlockEval31 k K G A n B q z :=
  DirectSum.toModule_lof (R:=k)
    (M:=fun n => (block k K A n B q : Type (u+1)))
    (φ:=fun n => wordTargetBlockEval31 k K G A n B q) n z

theorem wordTargetEval31_zeroWord (A B : BoundedCoh R) (q : ℤ) (f : Homogeneous A B q) :
    wordTargetEval31 k K G A B q (zeroWord k K f) = G.onZero A B q (ULift.up f) :=
  wordTargetEval31_wordIn k K G A B 0 q (ULift.up f)

theorem wordTargetEval31_layerIn (A B : BoundedCoh R) (n : ℕ) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    wordTargetEval31 k K G A B q (wordIn k K (n+1) q
        (layerIn k K (A:=A) (B:=B) n q i (ULift.up g ⊗ₜ[k] v))) =
      T.m (a:=obj A) (b:=obj i.1.val) (c:=obj B)
        (show (q+1-i.2)+(i.2-1) = q by omega) (G.onZero i.1.val B (q+1-i.2) (ULift.up g))
        (T.m (a:=obj A) (b:=obj i.1.val) (c:=obj i.1.val)
          (show (-1:ℤ)+i.2 = i.2-1 by omega) (G.eps i.1.val i.1.property)
          (wordTargetEval31 k K G A i.1.val i.2 (wordIn k K n i.2 v))) := by
  rw [wordTargetEval31_wordIn k K G A B (n+1) q,
    wordTargetEval31_wordIn k K G A i.1.val n i.2]
  exact wordTargetBlockEval31_layerIn k K G A B n q i (ULift.up g) v

#print axioms wordTargetBlockEval31_layerIn
#print axioms wordTargetEval31_wordIn
#print axioms wordTargetEval31_zeroWord
#print axioms wordTargetEval31_layerIn
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
