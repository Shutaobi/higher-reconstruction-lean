import HigherReconstruction.KCCo

/-! The homotopy component is equivalent to commutation in the given H* category. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Interval
open HHPrimitive.COS HHBarMap.DGSide BarCoderivation Enriched
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]
variable (B : DG k C) {X Y Z : O} {i j l : ℤ}

variable (f : B.chain.Cy X Y 0)

def passX (x : B.chain.Cy X X i) : B.chain.Cy X Y i := by
  have h : B.chain.d X X x.val = 0 := x.property.2
  refine ⟨B.chain.raw.mul x.val f.val,
    B.chain.raw.mul_mem' (i:=i) (j:=0) x.property.1 f.property.1 (add_zero i),?_⟩
  change B.chain.d X Y _ = 0
  rw [on_left, h,B.chain.raw.zero_mul]

def passY (y : B.chain.Cy Y Y i) : B.chain.Cy X Y i := by
  have h : B.chain.d Y Y y.val = 0 := y.property.2
  refine ⟨B.chain.raw.mul f.val y.val,
    B.chain.raw.mul_mem' (i:=0) (j:=i) f.property.1 y.property.1 (zero_add i),?_⟩
  change B.chain.d X Y _ = 0
  rw [on_right,h,B.chain.raw.mul_zero]

theorem read_X (x : B.chain.Cy X X i) : read B (passX B f x) = C.mul (read B x) (read B f) :=
  read_mul B x f _ (add_zero i) rfl

theorem read_Y (y : B.chain.Cy Y Y i) : read B (passY B f y) = C.mul (read B f) (read B y) :=
  read_mul B f y _ (zero_add i) rfl

theorem commute (x : B.chain.Cy X X i) (y : B.chain.Cy Y Y i) :
    C.mul (read B x) (read B f) = C.mul (read B f) (read B y) ↔
    ∃ h ∈ B.chain.raw.W X Y (i-1), B.chain.d X Y h = B.chain.raw.mul x.val f.val - B.chain.raw.mul f.val y.val := by
  rw [←read_X,←read_Y]
  exact read_eq B (passX B f x) (passY B f y)

theorem lift_of_commute (x : B.chain.Cy X X i) (y : B.chain.Cy Y Y i)
    (eq : C.mul (read B x) (read B f) = C.mul (read B f) (read B y)) :
    ∃ t : Cy (span B f) i, (src B f).cycles i t = x ∧ (tgt B f).cycles i t = y := by
  obtain ⟨h,hh,eh⟩ := (commute B f x y).mp eq
  have dx : B.chain.d X X x.val = 0 := x.property.2
  have dy : B.chain.d Y Y y.val = 0 := y.property.2
  have e : delta B f (x.val,y.val,h) = 0 := by
    rw [delta_at];dsimp only;rw [dx,dy,eh,sub_self];rfl
  exact ⟨⟨(x.val,y.val,h),⟨x.property.1,y.property.1,hh⟩,e⟩,rfl,rfl⟩

theorem commutes (t : Cy (span B f) i) :
    C.mul (read B ((src B f).cycles i t)) (read B f) =
      C.mul (read B f) (read B ((tgt B f).cycles i t)) := by
  let u : Total B X Y := t.val
  have e : delta B f u = 0 := t.property.2
  have g : B.chain.raw.mul u.1 f.val - B.chain.raw.mul f.val u.2.1 - B.chain.d X Y u.2.2 = 0 :=
    congrArg (fun a : Total B X Y => a.2.2) e
  exact (commute B f _ _).mpr ⟨u.2.2,middle_weight (B:=B) (X:=X) (Y:=Y) (i:=i)
    (x:=u) t.property.1,(sub_eq_zero.mp g).symm⟩

#print axioms commute
#print axioms lift_of_commute
#print axioms commutes

end HigherReconstruction.Periodic.Cat.DG.Interval
