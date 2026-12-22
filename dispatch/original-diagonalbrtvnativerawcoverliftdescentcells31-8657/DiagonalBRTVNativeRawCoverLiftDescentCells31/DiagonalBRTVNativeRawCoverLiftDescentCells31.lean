import HigherReconstruction.DiagonalBRTVNativeProjectiveCoverLiftRow31
import HigherReconstruction.DiagonalBRTVNativeProjectiveAcyclicDescentFrame31

/-! The raw Cover lift remembers actual adjacent degree maps and
extends them one row down. Only the already verified integer-distance
arithmetic is reused from the bounded acyclic descent; these cells
are defined on raw cochains without a lower cutoff. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower

open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeProjectiveAcyclicDescent31
  (rowIndex31 rowIndex_zero31 rowIndex_succ31 rowIndex_atDistance31)

universe u v
variable {R : Type u} [CommRing R] {A B P : Cochain.{u,v} R}

structure RawCoverLiftCell31 (p : Chain A B) (g : Chain P B) (n : ℤ) where
  current : P.X n →ₗ[R] A.X n
  successor : P.X (n + 1) →ₗ[R] A.X (n + 1)
  hits : ∀ x : P.X n, p.app n (current x) = g.app n x
  comm : ∀ x : P.X n, A.d n (current x) = successor (P.d n x)

namespace RawCoverLiftCell31
variable {p : Chain A B} {g : Chain P B}

def retag {a b : ℤ} (e : a = b) (c : RawCoverLiftCell31 p g a) :
    RawCoverLiftCell31 p g b := by
  cases e
  exact c

def lower (hp : Cover p) {n : ℤ} (hn : Module.Projective R (P.X n))
    (c : RawCoverLiftCell31 p g (n + 1)) : RawCoverLiftCell31 p g n :=
  let h := projectiveChainLiftThroughCover_descendRow31 p hp g n hn
    c.current c.successor c.hits c.comm
  ⟨h.choose,c.current,h.choose_spec.1,h.choose_spec.2⟩

variable (hp : Cover p) (hP : ∀ i, Module.Projective R (P.X i))
variable {U : ℤ} (top : RawCoverLiftCell31 p g U)

def byDistance : (m : ℕ) → RawCoverLiftCell31 p g (rowIndex31 U m) :=
  Nat.rec (motive := fun m => RawCoverLiftCell31 p g (rowIndex31 U m))
    (retag (rowIndex_zero31 U).symm top)
    (fun m above => lower hp (n:=rowIndex31 U (m + 1)) (hP _)
      (retag (rowIndex_succ31 U m).symm above))

theorem byDistance_succ_successor (m : ℕ) :
    (byDistance hp hP top (m + 1)).successor =
      (retag (rowIndex_succ31 U m).symm (byDistance hp hP top m)).current := rfl

def atIndex {n : ℤ} (hn : n ≤ U) : RawCoverLiftCell31 p g n :=
  retag (rowIndex_atDistance31 hn) (byDistance hp hP top (U - n).toNat)

private theorem retag_distance_eq (idx : ℕ → ℤ) (q : (j : ℕ) → RawCoverLiftCell31 p g (idx j))
    {a b : ℕ} (h : a = b) {n : ℤ} (ea : idx a = n) (eb : idx b = n) :
    retag ea (q a) = retag eb (q b) := by
  cases h
  rfl

private theorem retag_successor_overlap {a b n : ℤ}
    (q : RawCoverLiftCell31 p g a) (r : RawCoverLiftCell31 p g b)
    (e : b = a + 1) (ea : a = n) (eb : b = n + 1)
    (hh : q.successor = (retag e r).current) :
    (retag ea q).successor = (retag eb r).current := by
  cases ea
  exact hh

theorem atIndex_successor {n : ℤ} (hn : n + 1 ≤ U) :
    (atIndex hp hP top (n:=n) (by omega)).successor =
      (atIndex hp hP top hn).current := by
  let m : ℕ := (U - (n + 1)).toNat
  have hdist : (U - n).toNat = m + 1 := by
    change (U - n).toNat = (U - (n + 1)).toNat + 1
    omega
  have e₁ : rowIndex31 U m = n + 1 := rowIndex_atDistance31 hn
  have e₀ : rowIndex31 U (m + 1) = n := by
    have e := rowIndex_succ31 U m
    omega
  have h₀ : atIndex hp hP top (n:=n) (by omega) =
      retag e₀ (byDistance hp hP top (m + 1)) :=
    retag_distance_eq (rowIndex31 U) (byDistance hp hP top) hdist
      (rowIndex_atDistance31 (show n ≤ U by omega)) e₀
  exact (congrArg (fun q : RawCoverLiftCell31 p g n => q.successor) h₀).trans
    (retag_successor_overlap (byDistance hp hP top (m + 1)) (byDistance hp hP top m)
      (rowIndex_succ31 U m).symm e₀ e₁ (byDistance_succ_successor hp hP top m))

theorem atIndex_top : atIndex hp hP top (le_refl U) = top := by
  have hdist : (U - U).toNat = 0 := by simp
  have he : atIndex hp hP top (le_refl U) = retag (rowIndex_zero31 U) (byDistance hp hP top 0) :=
    retag_distance_eq (rowIndex31 U) (byDistance hp hP top) hdist
      (rowIndex_atDistance31 (le_refl U)) (rowIndex_zero31 U)
  have rloop {i j : ℤ} (e : i = j) (c : RawCoverLiftCell31 p g j) :
      retag e (retag e.symm c) = c := by
    cases e
    rfl
  exact he.trans (rloop (rowIndex_zero31 U) top)

#print axioms byDistance_succ_successor
#print axioms atIndex_successor
#print axioms atIndex_top
end RawCoverLiftCell31
end HigherReconstruction.DiagonalTower
end
