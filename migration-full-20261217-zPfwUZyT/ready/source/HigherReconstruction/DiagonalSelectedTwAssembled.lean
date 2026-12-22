import HigherReconstruction.HHCOSPath
import HigherReconstruction.DiagonalGraphSingleton
import HigherReconstruction.KGDiff
import HigherReconstruction.DiagonalConeSlide

/-! Read a direct-sum dg algebra as its original homogeneous pieces.
Quasi-isomorphisms are converted by lifting representatives through
the actual cohomology quotient of each homogeneous piece. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.DGRight
open DiagonalTower DiagonalWeights HHPrimitive HHBarMap HHBarMap.DGSide BarCoderivation
variable {k : Type} [Field k] (P : COS.AlgebraDG k) {X Y : COS.AlgebraDG k}
set_option maxHeartbeats 1250000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 150000

def weights : Cochain k where
  X i := P.W i
  d _ := P.d.restrict (fun _ h => P.valid.shift h)
  dd _ _ := Subtype.ext (P.valid.square _)

def multiply {i j n : ℤ} (e : i+j=n) :
    P.W i →ₗ[k] P.W j →ₗ[k] P.W n where
  toFun x := {
    toFun y := ⟨x.val*y.val,e ▸ P.valid.product x.property y.property⟩
    map_add' y z := Subtype.ext (mul_add x.val y.val z.val)
    map_smul' r z := Subtype.ext (mul_smul_comm r x.val z.val) }
  map_add' x y := LinearMap.ext (fun z => Subtype.ext (add_mul x.val y.val z.val))
  map_smul' r x := LinearMap.ext (fun z => Subtype.ext (smul_mul_assoc r x.val z.val))

theorem d_one : P.d 1 = 0 := by
  have h := P.valid.leibniz P.valid.unit 1
  rw [one_mul,mul_one,one_mul,show koszulSign k 0 = 1 by simp [koszulSign],one_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

def indexed : DiagonalDGA.Algebra.{0,0} k where
  c := weights P
  u := ⟨1,P.valid.unit⟩
  m := multiply P
  du := Subtype.ext (d_one P)
  unit x := ⟨Subtype.ext (one_mul x.val),Subtype.ext (mul_one x.val)⟩
  assoc _ _ x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  leibniz {i j n} e x y := by
    apply Subtype.ext
    change P.d (x.val*y.val) = P.d x.val*y.val + (twist i
      (multiply P (show i+(j+1)=n+1 by omega) x ((weights P).d j y))).val
    rw [P.valid.leibniz x.property]
    unfold koszulSign twist
    split
    · rw [one_smul]; rfl
    · rw [neg_one_smul]; rfl

def onPieces (f : COS.Edge X Y) : Chain (indexed X).c (indexed Y).c where
  app _ := f.f.alg.toLinearMap.restrict (fun _ h => f.f.grade h)
  comm _ _ := Subtype.ext (f.f.chain _).symm

theorem pieces_quasi (f : COS.Edge X Y) : Quasi (onPieces f) := by
  constructor
  · intro n y hy
    let b : At.cycles Y.W Y.d (n+1) :=
      ⟨y.val,y.property,show Y.d y.val = 0 from congrArg Subtype.val hy⟩
    obtain ⟨u,hu⟩ := (f.qi (n+1)).2 ((At.boundaries Y.W Y.d (n+1)).mkQ b)
    obtain ⟨x,rfl⟩ := (At.boundaries X.W X.d (n+1)).mkQ_surjective u
    rw [f.f.onH_mk,eq_comm,← sub_eq_zero,← map_sub,At.zero_iff,add_sub_cancel_right] at hu
    obtain ⟨a,ha,eq⟩ := hu
    refine ⟨⟨x.val,x.property.1⟩,Subtype.ext (show X.d x.val = 0 from x.property.2),
      ⟨a,ha⟩,Subtype.ext ?_⟩
    change Y.d a = y.val - f.f.alg x.val at eq
    change f.f.alg x.val + Y.d a = y.val
    rw [eq,add_comm,sub_add_cancel]
  · rintro n x hx ⟨a,ha⟩
    let b : At.cycles X.W X.d (n+1) :=
      ⟨x.val,x.property,show X.d x.val = 0 from congrArg Subtype.val hx⟩
    have h : (At.boundaries X.W X.d (n+1)).mkQ b = 0 := by
      apply (f.qi (n+1)).1
      rw [map_zero,f.f.onH_mk,At.zero_iff,add_sub_cancel_right]
      exact ⟨a.val,a.property,congrArg Subtype.val ha⟩
    rw [At.zero_iff,add_sub_cancel_right] at h
    obtain ⟨u,hu,e⟩ := h
    exact ⟨⟨u,hu⟩,Subtype.ext e⟩

def piece_arrow (f : COS.Edge X Y) :
    (Table.single (indexed X)).Arrow (Table.single (indexed Y)) where
  f _ _ := onPieces f
  one _ := Subtype.ext (map_one f.f.alg)
  mul _ x y := Subtype.ext (map_mul f.f.alg x.val y.val)
  quasi _ _ := pieces_quasi f

#print axioms multiply
#print axioms indexed
#print axioms pieces_quasi
#print axioms piece_arrow
end HigherReconstruction.PointRecovery.Morita.DGRight
end

/-! Reindexing after the original direct sum construction on a dg
algebra, by its actual inclusions into that direct sum. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.DGRight
open DiagonalTower DiagonalWeights HHPrimitive HHBarMap HHBarMap.DGSide BarCoderivation
open Assemble
attribute [local instance] Assemble.ring Assemble.alg
variable {k : Type} [Field k] (A : DiagonalDGA.Algebra.{0,0} k)
set_option maxHeartbeats 1250000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 150000

def pieces : Chain A.c (indexed (dg A)).c where
  app i := (put A i).rangeRestrict
  comm _ x := Subtype.ext (d_put A x)

theorem pieces_bijective (i : ℤ) : Function.Bijective ((pieces A).app i) := by
  constructor
  · intro x y h
    exact put_inj A i (congrArg Subtype.val h)
  · rintro ⟨x,⟨y,rfl⟩⟩
    exact ⟨y,rfl⟩

def restore : (Table.single A).Arrow (Table.single (indexed (dg A))) where
  f _ _ := pieces A
  one _ := rfl
  mul e x y := Subtype.ext (put_prod A e x y).symm
  quasi _ _ := DiagonalTriangle.bij_quasi _ _ (pieces_bijective A)

#print axioms pieces
#print axioms pieces_bijective
#print axioms restore
end HigherReconstruction.PointRecovery.Morita.DGRight
end
