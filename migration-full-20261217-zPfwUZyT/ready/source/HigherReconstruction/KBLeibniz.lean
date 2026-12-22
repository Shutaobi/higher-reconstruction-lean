import HigherReconstruction.KBDiff

/-! Leibniz identity, including the sign introduced by the shifted homotopy component. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Interval
open HHPrimitive.COS HHBarMap.DGSide BarCoderivation Enriched
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]

variable (B : DG k C) {X Y Z : O}

theorem sub_first (a b : B.chain.raw.Hom X Y) (c : B.chain.raw.Hom Y Z) :
    B.chain.raw.mul (a-b) c = B.chain.raw.mul a c - B.chain.raw.mul b c := by
  apply eq_sub_iff_add_eq.mpr
  rw [←B.chain.raw.add_mul,sub_add_cancel]

theorem sub_last (a : B.chain.raw.Hom X Y) (b c : B.chain.raw.Hom Y Z) :
    B.chain.raw.mul a (b-c) = B.chain.raw.mul a b - B.chain.raw.mul a c := by
  apply eq_sub_iff_add_eq.mpr
  rw [←B.chain.raw.mul_add,sub_add_cancel]

theorem minus (k : Type u) [Field k] (i : ℤ) :
    koszulSign k (i-1) = - koszulSign k i := by
  rw [sub_eq_add_neg,BarMarked.koszulSign_add]
  simp [koszulSign]

theorem plus (k : Type u) [Field k] (i : ℤ) :
    koszulSign k (i+1) = - koszulSign k i := by
  rw [BarMarked.koszulSign_add]
  simp [koszulSign]

theorem two (k : Type u) [Field k] (i : ℤ) :
    koszulSign k i * koszulSign k i = 1 := by
  unfold koszulSign
  split <;> simp

variable (f : B.chain.Cy X Y 0)

theorem rule {i : ℤ} {x : Total B X Y} (hx : x ∈ piece B X Y i)
    (y : Total B X Y) :
    delta B f (times B X Y x y) =
    times B X Y (delta B f x) y + koszulSign k i • times B X Y x (delta B f y) := by
  refine Prod.ext (B.chain.leibniz _ _ (left_weight hx))
    (Prod.ext (B.chain.leibniz _ _ (right_weight hx)) ?_)
  simp only [delta_at,times,Prod.snd_add,Prod.smul_snd,
    at_sign B (right_weight hx),at_sign B (B.chain.shift (right_weight hx)),
    map_add,smul_right,map_smul,B.chain.leibniz y.1 _ (middle_weight hx),
    B.chain.leibniz y.2.2 _ (right_weight hx),sub_first,sub_last,
    B.chain.raw.assoc,smul_add,smul_sub,smul_smul,two,one_smul]
  simp only [minus,plus,neg_smul]
  abel

#print axioms rule

end HigherReconstruction.Periodic.Cat.DG.Interval
