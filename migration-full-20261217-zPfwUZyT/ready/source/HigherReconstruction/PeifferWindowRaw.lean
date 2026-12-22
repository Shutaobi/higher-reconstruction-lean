import HigherReconstruction.PeifferWindow

/-! # Raw cohomology of the dg algebra and its literal good truncation
All equivalences are checked on cycle representatives. -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

open PeifferLinear PeifferBridge TwoTerm HHPrimitive HHBarMap.DGSide
namespace Windows
variable {R : Type u} [Ring R] [Algebra k R] (W : GoodDGCut.Model k R)
  (h : DirectSum.IsInternal W.gr.C)


def cycles (i : ℤ) : W.rawZ i ≃ₗ[k] At.cycles (dg W h).W (dg W h).d i where
  toFun x := ⟨x.val,x.property.1,W.rawZ_closed x⟩
  invFun x := ⟨x.val,x.property.1,Submodule.mem_top,(Submodule.mem_bot k).mpr x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def raw (i : ℤ) : W.rawH i ≃ₗ[k] COS.H (dg W h) i :=
  GoodDGCut.Model.linQuot (W.win.Bd i)
    ((At.boundaries (dg W h).W (dg W h).d i).mkQ.comp (cycles W h i).toLinearMap)
    ((Submodule.mkQ_surjective _).comp (cycles W h i).surjective)
    (fun x => (At.zero_iff (cycles W h i x)).trans (W.bd_raw x).symm)

theorem raw_mk {i : ℤ} (x : W.rawZ i) :
    raw W h i ((W.win.Bd i).mkQ x) =
      (At.boundaries (dg W h).W (dg W h).d i).mkQ (cycles W h i x) := rfl

variable {i : ℤ} (u : i ≤ 0)

def cutOf (x : W.rawZ i) : W.cut.C i := ⟨x.val, (piece W h i).le
  ((dg W h).piece_mem.mpr ⟨x.property.1,fun _ => W.rawZ_closed x,
    fun hi => False.elim (u.not_gt hi)⟩)⟩

def tauCycle (x : W.rawZ i) :
    At.cycles (dg W h).tau.W (dg W h).tau.d i :=
  ⟨into W h i (cutOf W h u x),into_mem W h _,Subtype.ext (W.rawZ_closed x)⟩

def firstCycle (x : W.rawZ i) :
    At.cycles (first W h).W (first W h).d i :=
  ((dg W h).neg.projection (-1)).cycles i (tauCycle W h u x)

theorem firstCycle_val (x : W.rawZ i) :
    (firstCycle W h u x).val = elem W h i (cutOf W h u x) := rfl

def rawWindow (l : -1 ≤ i) (u : i ≤ 0) : W.rawH i ≃ₗ[k] COS.H (first W h) i :=
  (raw W h i).trans ((dg W h).windowEquiv l u)

theorem rawWindow_mk (l : -1 ≤ i) (x : W.rawZ i) :
    rawWindow W h l u ((W.win.Bd i).mkQ x) =
      (At.boundaries (first W h).W (first W h).d i).mkQ (firstCycle W h u x) := by
  let D := dg W h
  let z : COS.H D.tau i := (At.boundaries D.tau.W D.tau.d i).mkQ (tauCycle W h u x)
  have e : (D.inclEquiv i u).symm (raw W h i ((W.win.Bd i).mkQ x)) = z := by
    apply (D.inclEquiv i u).injective
    rw [LinearEquiv.apply_symm_apply]; rfl
  exact congrArg ((D.neg.projection (-1)).onH i) e

#print axioms raw
#print axioms rawWindow_mk
end Windows
end HigherReconstruction.PeifferBar

