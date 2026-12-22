import HigherReconstruction.KBWeight

/-! The homotopy coordinate measures the failure of the square to commute strictly. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Interval
open HHPrimitive.COS HHBarMap.DGSide BarCoderivation Enriched
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]

variable (B : DG k C) {X Y : O} (f : B.chain.Cy X Y 0)

def delta : Module.End k (Total B X Y) where
  toFun x := (B.chain.d X X x.1, B.chain.d Y Y x.2.1,
    B.chain.raw.mul x.1 f.val - B.chain.raw.mul f.val x.2.1 - B.chain.d X Y x.2.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,B.chain.raw.add_mul,B.chain.raw.mul_add,Prod.mk_add_mk]
    rw [add_sub_add_comm,add_sub_add_comm]
  map_smul' r x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_left,smul_right,
      RingHom.id_apply,Prod.smul_mk,smul_sub]

theorem delta_at (x : Total B X Y) :
    delta B f x = (B.chain.d X X x.1, B.chain.d Y Y x.2.1,
      B.chain.raw.mul x.1 f.val - B.chain.raw.mul f.val x.2.1 - B.chain.d X Y x.2.2) := rfl

theorem step {i : ℤ} {x : Total B X Y} (hx : x ∈ piece B X Y i) :
    delta B f x ∈ piece B X Y (i+1) := by
  have r : f.val ∈ B.chain.raw.W X Y 0 := f.property.1
  have u := B.chain.shift (middle_weight hx)
  rw [sub_add_cancel] at u
  refine ⟨B.chain.shift (left_weight hx),B.chain.shift (right_weight hx),?_⟩
  change B.chain.raw.mul x.1 f.val - B.chain.raw.mul f.val x.2.1 - B.chain.d X Y x.2.2 ∈ B.chain.raw.W X Y (i+1-1)
  rw [add_sub_cancel_right]
  exact (B.chain.raw.W X Y _).sub_mem
    ((B.chain.raw.W X Y _).sub_mem (B.chain.raw.mul_mem' (left_weight hx) r (add_zero i))
      (B.chain.raw.mul_mem' r (right_weight hx) (zero_add i))) u

theorem on_left (a : B.chain.raw.Hom X X) :
    B.chain.d X Y (B.chain.raw.mul a f.val) = B.chain.raw.mul (B.chain.d X X a) f.val := by
  have h : B.chain.d X Y f.val = 0 := f.property.2
  rw [B.chain.leibniz _ _ (show f.val ∈ B.chain.raw.W X Y 0 from f.property.1), h,B.chain.raw.mul_zero,zero_add]
  simp [koszulSign]

theorem on_right (b : B.chain.raw.Hom Y Y) :
    B.chain.d X Y (B.chain.raw.mul f.val b) = B.chain.raw.mul f.val (B.chain.d Y Y b) := by
  have h : B.chain.d X Y f.val = 0 := f.property.2
  refine all_weights (p:=B.chain.raw.space k Y Y) b
    (fun x => B.chain.d X Y (B.chain.raw.mul f.val x) = B.chain.raw.mul f.val (B.chain.d Y Y x)) ?_ ?_ ?_ (B.chain.internal Y Y)
  · intro i x hx
    rw [B.chain.leibniz _ _ (show x ∈ B.chain.raw.W Y Y i from hx),h,B.chain.raw.zero_mul,smul_zero,add_zero]
  · dsimp only;rw [map_zero,B.chain.raw.mul_zero,map_zero]
  · intro a b ha hb;rw [B.chain.raw.mul_add,map_add,ha,hb,map_add,B.chain.raw.mul_add]

theorem square (x : Total B X Y) : delta B f (delta B f x) = 0 := by
  simp only [delta_at,map_sub,B.chain.zero,on_left,on_right,sub_zero,sub_self]
  rfl

#print axioms step
#print axioms square

end HigherReconstruction.Periodic.Cat.DG.Interval
