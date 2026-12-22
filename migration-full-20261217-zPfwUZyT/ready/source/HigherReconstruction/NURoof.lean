import HigherReconstruction.HHPeriodTau
import HigherReconstruction.HHCOSTauPath

/-! Good truncation reads a comparison on a marked roof, not only on
a specified pair of cochain models. The middle source can have terms
in positive degrees. -/
noncomputable section
namespace HigherReconstruction.Periodic.Booth
open HHPrimitive.COS HHBarMap.DGSide
universe u
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
variable {k : Type u} [Field k] {A X Y L : AlgebraDG k}

def restrictDomain (b : Booth X Y) : Booth X.tau Y where
  xi := X.incl.thenMap b.xi
  comparison i h := by
    have e : ⇑((X.incl.thenMap b.xi).onH i) = ⇑(b.xi.onH i) ∘ ⇑(X.incl.onH i) :=
      funext (X.incl.thenMap_H b.xi i)
    rw [e]
    exact (b.comparison i h).comp (X.incl_bijective i h)

theorem restrict_read (b : Booth X Y) (i : ℤ) (hi : i ≤ 0) (x : H X i) :
    (b.restrictDomain.edge X.tau_nonpositive).equiv i ((X.inclEquiv i hi).symm x) =
      (Y.inclEquiv i hi).symm (b.xi.onH i x) := by
  apply (Y.inclEquiv i hi).injective
  rw [LinearEquiv.apply_symm_apply]
  change Y.incl.onH i ((b.restrictDomain.factor X.tau_nonpositive).onH i
    ((X.inclEquiv i hi).symm x)) = _
  rw [← StrictDG.thenMap_H,b.restrictDomain.square]
  change (X.incl.thenMap b.xi).onH i _ = _
  rw [StrictDG.thenMap_H]
  exact congrArg (b.xi.onH i) ((X.inclEquiv i hi).apply_symm_apply x)

structure Roof (A L : AlgebraDG k) where
  X : AlgebraDG k
  Y : AlgebraDG k
  left : Zigzag A X
  middle : Booth X Y
  right : Zigzag Y L

namespace Roof
variable (r : Roof A L) (c : A.Connective)

def applyH (i : ℤ) (x : H A i) : H L i :=
  r.right.equiv i (r.middle.xi.onH i (r.left.equiv i x))

def target {T : AlgebraDG k} (p : Zigzag L T) : Roof A T :=
  ⟨r.X,r.Y,r.left,r.middle,r.right.concat p⟩

theorem target_read {T : AlgebraDG k} (p : Zigzag L T) (i : ℤ) (x : H A i) :
    (r.target p).applyH i x = p.equiv i (r.applyH i x) := by
  change (r.right.concat p).equiv i _ = _
  rw [Zigzag.concat_equiv]
  rfl

def cut : Zigzag A L.tau :=
  ((((Zigzag.nil A).bwd ⟨A.incl,A.incl_quasi_iff.mpr c⟩).concat r.left.tau).fwd
    (r.middle.restrictDomain.edge r.X.tau_nonpositive)).concat r.right.tau

theorem cut_read (i : ℤ) (hi : i ≤ 0) (x : H A i) :
    L.incl.onH i ((r.cut c).equiv i x) = r.applyH i x := by
  let e : Edge A.tau A := ⟨A.incl,A.incl_quasi_iff.mpr c⟩
  have h : (e.equiv i).symm x = (A.inclEquiv i hi).symm x := by
    apply (e.equiv i).injective
    rw [LinearEquiv.apply_symm_apply]
    exact ((A.inclEquiv i hi).apply_symm_apply x).symm
  rw [cut,Zigzag.concat_equiv,Zigzag.equiv_fwd,Zigzag.concat_equiv,Zigzag.equiv_bwd,
    Zigzag.equiv_nil,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.refl_apply,h,
    Zigzag.tau_equiv _ i hi,r.middle.restrict_read i hi,Zigzag.tau_equiv _ i hi]
  exact (L.inclEquiv i hi).apply_symm_apply _

end Roof
end HigherReconstruction.Periodic.Booth
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.Periodic.Booth.restrictDomain
#print axioms HigherReconstruction.Periodic.Booth.restrict_read
#print axioms HigherReconstruction.Periodic.Booth.Roof
#print axioms HigherReconstruction.Periodic.Booth.Roof.applyH
#print axioms HigherReconstruction.Periodic.Booth.Roof.target
#print axioms HigherReconstruction.Periodic.Booth.Roof.target_read
#print axioms HigherReconstruction.Periodic.Booth.Roof.cut
#print axioms HigherReconstruction.Periodic.Booth.Roof.cut_read
