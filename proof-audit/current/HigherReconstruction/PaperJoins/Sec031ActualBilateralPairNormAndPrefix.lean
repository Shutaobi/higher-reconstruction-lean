import HigherReconstruction.HHAngularCFIntrinsic
import HigherReconstruction.OddRoofPowerGraft

/-! No Taylor map, Seven predicate, graph weight or target operation occurs.
The common output is the genuine positive invariant word with the bracket
inserted ahead of the original complement. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.NativePairNorm31
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof HigherReconstruction.OddRoof.DiscChart
open PolyComparison.Flow PolyComparison Grid Grid.Sym Grid.Sym.Power
open scoped Classical DirectSum
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

/-- The symmetry is proved from the actual TWO oriented muTau terms. -/
theorem actual_bilateral_flip31 (o : Weight.Labels I) (i j t : Weight.Key I) :
    Grid.CFSource.B o k j i t =
      Weight.χ k (Stokes.susp i * Stokes.susp j) * Grid.CFSource.B o k i j t := by
  let A := Grid.deg i + 1
  let B := Grid.deg j + 1
  let x := Grid.CFSource.ordinary k o i
  let y := Grid.CFSource.ordinary k o j
  have flip : Grid.CFSource.bilateral o B A y x =
      Weight.χ k (A*B) • Grid.CFSource.bilateral o A B x y := by
    change Grid.CFSource.muTau o B y x + Weight.χ k (B*A) • Grid.CFSource.muTau o A x y =
      Weight.χ k (A*B) • (Grid.CFSource.muTau o A x y + Weight.χ k (A*B) • Grid.CFSource.muTau o B y x)
    rw [mul_comm B A, smul_add, smul_smul, Weight.sign_square, one_smul]
    exact add_comm _ _
  have hs : Weight.χ k (A*B) = Weight.χ k (Stokes.susp i * Stokes.susp j) := by
    apply Weight.sign_congr
    have h : A*B = Stokes.susp i * Stokes.susp j + 2*(Grid.deg i+Grid.deg j) := by
      dsimp [A,B,Stokes.susp]
      ring
    rw [h]
    omega
  unfold Grid.CFSource.B
  rw [flip,map_smul,smul_eq_mul,hs]

/-- First pull the larger position to the front, then the smaller one.
Neither original strict prefix needs an omission in this order. -/
def reverseExponent31 {n : ℕ} (X : Fin n → Weight.Key I) (p : Ordered n) : ℤ :=
  (∑ a ∈ Finset.Iio p.val.2, Stokes.susp (X p.val.2) * Stokes.susp (X a)) +
  (∑ a ∈ Finset.Iio p.val.1, Stokes.susp (X p.val.1) * Stokes.susp (X a))

theorem collision_coefficient31 {n : ℕ} (o : Weight.Labels I) (X : Fin n → Weight.Key I)
    (p : Ordered n) (t : Weight.Key I) :
    Weight.χ k (reverseExponent31 X p) * Grid.CFSource.B o k (X p.val.2) (X p.val.1) t =
    Weight.χ k (Stokes.exponent X p) * Grid.CFSource.B o k (X p.val.1) (X p.val.2) t := by
  let d := Stokes.susp (X p.val.1) * Stokes.susp (X p.val.2)
  have rev : reverseExponent31 X p = Stokes.exponent X p + d := by
    dsimp [reverseExponent31,Stokes.exponent,d]
    omega
  rw [rev,Weight.sign_sum,actual_bilateral_flip31 (k:=k) o (X p.val.1) (X p.val.2) t]
  change (_ * Weight.χ k d) * (Weight.χ k d * _) = _
  rw [mul_assoc,← mul_assoc (Weight.χ k d) (Weight.χ k d),Weight.sign_square,one_mul]

/-- Degree-one coderivation crossing a prefix: includes the additional
prefix degree; this is not the sign of permuting the original two keys. -/
theorem collision_prefix31 (o : Weight.Labels I) (i j t : Weight.Key I)
    (ht : t ∈ Unsuspend.support (Grid.CFSource.B o k) i j) (D : ℤ) :
    (Stokes.susp i + Stokes.susp j)*D + D = Stokes.susp t*D := by
  have hmem : t ∈ Grid.lane I (W:=2) (by decide) (Grid.deg i + Grid.deg j)
      (Weight.wt 2 i + Weight.wt 2 j) := (Finset.mem_filter.mp ht).1
  rw [Grid.lane_iff] at hmem
  have h : Grid.deg t = Grid.deg i + Grid.deg j := hmem.1
  simp only [Stokes.susp,h]
  ring

private theorem flipped_support31 (o : Weight.Labels I) (i j : Weight.Key I) :
    Unsuspend.support (Grid.CFSource.B o k) j i = Unsuspend.support (Grid.CFSource.B o k) i j := by
  ext t
  have nz : Weight.χ k (Stokes.susp i * Stokes.susp j) ≠ 0 := by
    intro h
    have hh : Weight.χ k (Stokes.susp i * Stokes.susp j) * Weight.χ k (Stokes.susp i * Stokes.susp j) = 1 :=
      by rw [Weight.sign_square]
    rw [h,zero_mul] at hh
    exact zero_ne_one hh
  simp only [Unsuspend.support,Finset.mem_filter]
  rw [add_comm (Grid.deg j) (Grid.deg i),add_comm (Weight.wt 2 j) (Weight.wt 2 i),
    actual_bilateral_flip31 (k:=k) o i j t]
  simp [nz]

/-- The two summands in the main result really index *all* oriented distinct
position pairs; labels themselves need not be distinct. -/
def orientedPositions31 (n : ℕ) : {q : Fin n × Fin n // q.1 ≠ q.2} ≃ Ordered n × Bool where
  toFun q := if h : q.val.1 < q.val.2 then (⟨q.val,h⟩,false)
    else (⟨(q.val.2,q.val.1),lt_of_le_of_ne (le_of_not_gt h) q.property.symm⟩,true)
  invFun z := if z.2 then ⟨(z.1.val.2,z.1.val.1),ne_of_gt z.1.property⟩
    else ⟨z.1.val,ne_of_lt z.1.property⟩
  left_inv := by
    rintro ⟨⟨a,b⟩,h⟩
    by_cases hlt : a < b <;> simp [hlt]
  right_inv := by
    rintro ⟨⟨⟨a,b⟩,h⟩,t⟩
    cases t <;> simp [h,not_lt_of_ge (le_of_lt h)]

variable [CharZero k]
abbrev PositiveInv31 (k I : Type) [Field k] [CharZero k] [Fintype I] [DecidableEq I] :=
  ⨁ r : ℕ, Inv k I (r+1)

def fused31 {n : ℕ} (X : Fin n → Weight.Key I) (p : Ordered n) (t : Weight.Key I) :
    PositiveInv31 k I :=
  let l := Grid.sublist X (mark p)ᶜ
  DirectSum.lof k ℕ (fun r => Inv k I (r+1)) l.length (polarized k (t::l).get)

def pairTerm31 {n : ℕ} (o : Weight.Labels I) (X : Fin n → Weight.Key I) (p : Ordered n)
    (rev : Bool) : PositiveInv31 k I :=
  let a := X (if rev then p.val.2 else p.val.1)
  let b := X (if rev then p.val.1 else p.val.2)
  let e := if rev then reverseExponent31 X p else Stokes.exponent X p
  ∑ t ∈ Unsuspend.support (Grid.CFSource.B o k) a b,
    (Weight.χ k e * Grid.CFSource.B o k a b t) • fused31 X p t

/-- The two distinct orderings of the SAME pair, all original Laurent keys;
this includes the real fused invariant before any Taylor reader. -/
theorem half_both_orderings31 {n : ℕ} (o : Weight.Labels I) (X : Fin n → Weight.Key I)
    (p : Ordered n) :
    (2:k)⁻¹ • (pairTerm31 (k:=k) o X p false + pairTerm31 (k:=k) o X p true) =
      pairTerm31 (k:=k) o X p false := by
  have flip : pairTerm31 (k:=k) o X p true = pairTerm31 (k:=k) o X p false := by
    change (∑ t ∈ Unsuspend.support (Grid.CFSource.B o k) (X p.val.2) (X p.val.1),
      (Weight.χ k (reverseExponent31 X p) * Grid.CFSource.B o k (X p.val.2) (X p.val.1) t) • fused31 (k:=k) X p t) =
      ∑ t ∈ Unsuspend.support (Grid.CFSource.B o k) (X p.val.1) (X p.val.2),
      (Weight.χ k (Stokes.exponent X p) * Grid.CFSource.B o k (X p.val.1) (X p.val.2) t) • fused31 (k:=k) X p t
    rw [flipped_support31 (k:=k) o (X p.val.1) (X p.val.2)]
    exact Finset.sum_congr rfl fun t _ => congrArg (fun c : k => c • fused31 X p t)
      (collision_coefficient31 (k:=k) o X p t)
  rw [flip,← two_smul k,inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)]

theorem all_original_pairs31 {n : ℕ} (o : Weight.Labels I) (X : Fin n → Weight.Key I) :
    (2:k)⁻¹ • (∑ p : Ordered n, (pairTerm31 (k:=k) o X p false + pairTerm31 (k:=k) o X p true)) =
      ∑ p : Ordered n, pairTerm31 (k:=k) o X p false := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => half_both_orderings31 o X p

#print axioms actual_bilateral_flip31
#print axioms collision_coefficient31
#print axioms collision_prefix31
#print axioms all_original_pairs31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.NativePairNorm31
end