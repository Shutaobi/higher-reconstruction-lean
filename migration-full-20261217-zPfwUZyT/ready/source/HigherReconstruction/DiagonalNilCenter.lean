import HigherReconstruction.DiagonalEnhancementPull
import HigherReconstruction.DiagonalPointHZero
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


namespace Center

def unit (L : Table.{u,v,w} k S) : L.Center where
  val i := L.ident i
  natural f := ((unitH f).1).trans (unitH f).2.symm

def product (x y : L.Center) : L.Center where
  val i := L.comp (zero_add 0) (x.val i) (y.val i)
  natural {i j} f := by
    rw [L.reassocH (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),y.natural,
      ← L.reassocH (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),x.natural,
      L.reassocH (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0)]

def power (x : L.Center) : ℕ → L.Center
  | 0 => unit L
  | n+1 => (x.power n).product x

def asRing (x : L.Center) (i : S) : H0 (L.atLabel i) := x.val i

theorem asRing_mul (x y : L.Center) (i : S) :
    (x.product y).asRing i = x.asRing i * y.asRing i := by
  suffices h : ∀ p q : L.Hom i i 0,
      (show H0 (L.atLabel i) from L.comp (zero_add 0) p q) =
        (show H0 (L.atLabel i) from p) * (show H0 (L.atLabel i) from q) from h _ _
  intro p q
  obtain ⟨p,rfl⟩ := (exacts _ _).mkQ_surjective p
  obtain ⟨q,rfl⟩ := (exacts _ _).mkQ_surjective q
  rw [comp_cls]
  exact (H0.product (L.atLabel i) p q).symm

theorem asRing_pow (x : L.Center) (i : S) (n : ℕ) :
    (x.power n).asRing i = x.asRing i ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [power,asRing_mul,ih,pow_succ]

theorem nil_iff (x : L.Center) (i : S) :
    IsNilpotent (x.asRing i) ↔ ∃ n : ℕ, (x.power n).val i = 0 := by
  change (∃ n : ℕ, x.asRing i ^ n = 0) ↔ _
  simp only [← asRing_pow]
  rfl

#print axioms asRing_mul
#print axioms nil_iff
end Center
end Table
end HigherReconstruction.PointRecovery.Morita
end
