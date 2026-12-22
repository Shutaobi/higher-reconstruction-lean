import HigherReconstruction.HHCOSIdeal

/-!
# Basis-free good quotient as an actual unital dg algebra

Transport of the formulas in HHBarGoodCut to the grading supplied
by the intermediate algebra, rather than a DGSide basis.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open DGSide

universe u
variable {k : Type u} [Field k] {X Y Z : AlgebraDG k}

namespace Negative
variable (P : Negative k) (c : ℤ)


abbrev Trunc := P.D.T ⧸ P.cutIdeal c

def projCut : P.D.T →ₐ[k] P.Trunc c := Ideal.Quotient.mkₐ k (P.cutIdeal c)

theorem projCut_surj : Function.Surjective (P.projCut c) := Ideal.Quotient.mkₐ_surjective _ _

theorem projCut_zero (x : P.D.T) : P.projCut c x = 0 ↔ x ∈ P.discard c :=
  Ideal.Quotient.eq_zero_iff_mem (I:=P.cutIdeal c)

theorem projCut_below {i : ℤ} {x : P.D.T} (lt : i < c) (hx : x ∈ P.D.W i) : P.projCut c x = 0 :=
  (P.projCut_zero c x).mpr (P.drop_low c hx lt)

theorem projCut_at {x : P.D.T} (hx : x ∈ P.D.W c) :
    P.projCut c x = 0 ↔ ∃ y ∈ P.D.W (c-1), P.D.d y = x :=
  (P.projCut_zero c x).trans (P.discard_at c hx)

theorem projCut_above {i : ℤ} {x : P.D.T} (gt : c < i) (hx : x ∈ P.D.W i) :
    P.projCut c x = 0 ↔ x = 0 :=
  (P.projCut_zero c x).trans (P.discard_above c gt hx)

def descend {V : Type u} [AddCommGroup V] [Module k V] (F : P.D.T →ₗ[k] V) (kill : P.discard c ≤ LinearMap.ker F) :
    P.Trunc c →ₗ[k] V :=
  (P.discard c).liftQ F kill

theorem descend_mk {V : Type u} [AddCommGroup V] [Module k V] (F : P.D.T →ₗ[k] V) (kill : P.discard c ≤ LinearMap.ker F) (x : P.D.T) :
    P.descend c F kill (P.projCut c x) = F x := rfl

def induce (F : P.D.T →ₗ[k] P.D.T) (stable : P.discard c ≤ (P.discard c).comap F) :
    P.Trunc c →ₗ[k] P.Trunc c :=
  P.descend c ((P.projCut c).toLinearMap.comp F) (fun x hx => (P.projCut_zero c (F x)).mpr (stable hx))

def truncD : P.Trunc c →ₗ[k] P.Trunc c := P.induce c P.D.d (P.discard_d c)

def truncW (i : ℤ) : Submodule k (P.Trunc c) := (P.D.W i).map (P.projCut c).toLinearMap

def truncProject (i : ℤ) : P.Trunc c →ₗ[k] P.Trunc c :=
  P.induce c (P.D.projection i) (P.project_discard c i)

theorem truncD_mk (x : P.D.T) : P.truncD c (P.projCut c x) = P.projCut c (P.D.d x) := rfl

theorem truncProject_mk (i : ℤ) (x : P.D.T) :
    P.truncProject c i (P.projCut c x) = P.projCut c (P.D.projection i x) := rfl

theorem truncD_sq (x : P.Trunc c) : P.truncD c (P.truncD c x) = 0 := by
  obtain ⟨y,rfl⟩ := P.projCut_surj c x
  rw [truncD_mk,truncD_mk,P.D.valid.square,map_zero]

theorem truncD_one : P.truncD c 1 = 0 := by
  rw [← map_one (P.projCut c),P.truncD_mk,P.D.d_one,map_zero]

theorem trunc_mem {i : ℤ} {x : P.D.T} (hx : x ∈ P.D.W i) :
    P.projCut c x ∈ P.truncW c i := ⟨x,hx,rfl⟩

theorem trunc_repr {i : ℤ} {y : P.Trunc c} (hy : y ∈ P.truncW c i) :
    ∃ x ∈ P.D.W i, P.projCut c x = y := hy

theorem trunc_grade {i : ℤ} {x : P.Trunc c} (hx : x ∈ P.truncW c i) :
    P.truncD c x ∈ P.truncW c (i+1) := by
  obtain ⟨x,xh,rfl⟩ := P.trunc_repr c hx
  rw [P.truncD_mk]
  exact P.trunc_mem c (P.D.valid.shift xh)

theorem trunc_mul_grade {i j : ℤ} {x y : P.Trunc c}
    (hx : x ∈ P.truncW c i) (hy : y ∈ P.truncW c j) :
    x*y ∈ P.truncW c (i+j) := by
  obtain ⟨x,xh,rfl⟩ := P.trunc_repr c hx
  obtain ⟨y,yh,rfl⟩ := P.trunc_repr c hy
  rw [← map_mul]
  exact P.trunc_mem c (P.D.valid.product xh yh)

theorem trunc_leibniz {i : ℤ} {x : P.Trunc c} (hx : x ∈ P.truncW c i) (y : P.Trunc c) :
    P.truncD c (x*y) = P.truncD c x * y + koszulSign k i • (x * P.truncD c y) := by
  obtain ⟨x,xh,rfl⟩ := P.trunc_repr c hx
  obtain ⟨y,rfl⟩ := P.projCut_surj c y
  rw [← map_mul,truncD_mk,truncD_mk,truncD_mk,P.D.valid.leibniz xh,map_add,map_smul,map_mul,map_mul]

theorem trunc_below {i : ℤ} (lt : i < c) : P.truncW c i = ⊥ := by
  apply bot_unique
  intro y hy
  obtain ⟨x,hx,rfl⟩ := P.trunc_repr c hy
  exact P.projCut_below c lt hx

theorem trunc_above {i : ℤ} (hi : 0 < i) : P.truncW c i = ⊥ := by
  rw [truncW,P.nonpos _ hi,Submodule.map_bot]

theorem trunc_spans : (⨆ i, P.truncW c i) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := P.projCut_surj c y
  apply P.all_weights (L:=(⨆ i, P.truncW c i).comap (P.projCut c).toLinearMap) _ x
  intro i _ z hz
  exact (le_iSup (P.truncW c) i) (P.trunc_mem c hz)

theorem trunc_internal : DirectSum.IsInternal (P.truncW c) := by
  apply internal_of_weight_projection _ (P.truncProject c) (P.trunc_spans c)
  · intro i y hy
    obtain ⟨x,hx,rfl⟩ := P.trunc_repr c hy
    rw [truncProject_mk,P.D.hit hx]
  · intro i j ne y hy
    obtain ⟨x,hx,rfl⟩ := P.trunc_repr c hy
    rw [truncProject_mk,P.D.miss ne hx,map_zero]


def good : AlgebraDG k where
  T := P.Trunc c
  W := P.truncW c
  d := P.truncD c
  valid := {
    grading := P.trunc_internal c
    unit := by simpa only [map_one] using P.trunc_mem c P.D.valid.unit
    product := fun x y => P.trunc_mul_grade c x y
    shift := fun x => P.trunc_grade c x
    square := P.truncD_sq c
    leibniz := fun x => P.trunc_leibniz c x }

def projection : StrictDG P.D.W P.D.d (P.good c).W (P.good c).d where
  alg := P.projCut c
  grade h := P.trunc_mem c h
  chain _ := rfl

end Negative

end HigherReconstruction.HHPrimitive.COS
