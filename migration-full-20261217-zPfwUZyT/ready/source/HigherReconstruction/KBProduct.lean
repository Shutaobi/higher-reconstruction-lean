import HigherReconstruction.KBSigned

/-!
For a degree-zero closed arrow f : X → Y the middle graded algebra has
underlying total space End(X) × End(Y) × Hom(X,Y)[-1].  The third
component changes parity. Our notation for composition is first a, then b.
-/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Interval
open HHPrimitive.COS HHBarMap.DGSide BarCoderivation Enriched
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]
variable (B : DG k C) (X Y : O)

abbrev Total := B.chain.raw.Hom X X × B.chain.raw.Hom Y Y × B.chain.raw.Hom X Y

def unit : Total B X Y := (B.chain.raw.one X,B.chain.raw.one Y,0)

def times (x y : Total B X Y) : Total B X Y :=
  (B.chain.raw.mul y.1 x.1, B.chain.raw.mul y.2.1 x.2.1,
    B.chain.raw.mul y.1 x.2.2 + B.chain.raw.mul y.2.2 (sign B Y Y x.2.1))

theorem unit_left (a : Total B X Y) : times B X Y (unit B X Y) a = a := by
  simp only [times,unit,sign_id,B.chain.raw.mul_one,B.chain.raw.mul_zero,zero_add]

theorem unit_right (a : Total B X Y) : times B X Y a (unit B X Y) = a := by
  simp only [times,unit,B.chain.raw.one_mul,B.chain.raw.zero_mul,add_zero]

theorem associate (a b c : Total B X Y) :
    times B X Y (times B X Y a b) c = times B X Y a (times B X Y b c) := by
  simp only [times,B.chain.raw.assoc,B.chain.raw.mul_add,B.chain.raw.add_mul,sign_mul,add_assoc]

theorem scales_left (r : k) (a b : Total B X Y) :
    times B X Y (r • a) b = r • times B X Y a b := by
  simp only [times,Prod.smul_fst,Prod.smul_snd,map_smul,smul_right,smul_add,Prod.smul_mk]

theorem scales_right (r : k) (a b : Total B X Y) :
    times B X Y a (r • b) = r • times B X Y a b := by
  simp only [times,Prod.smul_fst,Prod.smul_snd,smul_left,smul_add,Prod.smul_mk]

def ring : Ring (Total B X Y) where
  __ := inferInstanceAs (AddCommGroup (Total B X Y))
  one := unit B X Y
  mul := times B X Y
  mul_one := unit_right B X Y
  one_mul := unit_left B X Y
  mul_assoc := associate B X Y
  left_distrib a b c := by
    change times B X Y a (b+c) = times B X Y a b + times B X Y a c
    simp only [times,Prod.fst_add,Prod.snd_add,B.chain.raw.add_mul,Prod.mk_add_mk]
    rw [add_add_add_comm]
  right_distrib a b c := by
    change times B X Y (a+b) c = times B X Y a c + times B X Y b c
    simp only [times,Prod.fst_add,Prod.snd_add,map_add,B.chain.raw.mul_add,Prod.mk_add_mk]
    rw [add_add_add_comm]
  zero_mul a := by
    change times B X Y 0 a = 0
    simp only [times,Prod.fst_zero,Prod.snd_zero,map_zero,B.chain.raw.mul_zero,zero_add]
    rfl
  mul_zero a := by
    change times B X Y a 0 = 0
    simp only [times,Prod.fst_zero,Prod.snd_zero,B.chain.raw.zero_mul,zero_add]
    rfl

def algebra : letI := ring B X Y; Algebra k (Total B X Y) :=
  letI := ring B X Y
  Algebra.ofModule (scales_left B X Y) (scales_right B X Y)

#print axioms ring
#print axioms algebra
end HigherReconstruction.Periodic.Cat.DG.Interval
