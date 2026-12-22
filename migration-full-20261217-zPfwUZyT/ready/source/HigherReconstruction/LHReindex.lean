import HigherReconstruction.LDTransfer
import HigherReconstruction.HHBCAnchorRead

/-! Change only the raw coordinates on an LH inclusion. The algebra,
section on cycles and quotient marking are unchanged. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap COS
open HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 3200
variable {k : Type u} [Field k] {X Y : Live k}

def identical (X : Live k) : Edge X.val X.val :=
  ⟨StrictDG.ident X.val.W X.val.d,StrictDG.quasi_ident X.val.W X.val.d⟩

variable {P : Coordinates X} {F : Frame X} (U : Up P F) (R : Coordinates X)

def Up.reindex : Up R F where
  s := U.s
  mark := U.mark
  f := through U.f (strictEdge (identical X) P.r R.r)
  strict := Anchor.strict _ _ U.strict (strictEdge_strict (identical X) _ _ P.actual_unit R.actual_unit)
  grade := by
    apply word_read_grade
    intro i
    rw [Anchor.bar,← LinearMap.comp_assoc,
      expand_commutes_project _ P.w R.w (P.strict_grade R (identical X)),LinearMap.comp_assoc,
      expand_commutes_project _ F.wt P.w U.grade,LinearMap.comp_assoc]
  chain := Anchor.chain _ _ _ _ _ U.chain (P.strict_chain R (identical X))
  read a := by
    rw [← unary_single (through U.f (strictEdge (identical X) P.r R.r)) a,Anchor.first,strictEdge_first,LinearMap.comp_apply,unary_single,U.read]
    let z := (DFinsupp.lsum k (fun n => (Cy X n).subtype))
      (lift U.s F (Finsupp.single a 1))
    change R.r.symm (P.r (P.r.symm z)) = R.r.symm z
    rw [LinearEquiv.apply_symm_apply]

theorem Up.reindex_mark (n : ℤ) (x : COS.H X.val n) : (U.reindex R).s n x = U.s n x := rfl

theorem Up.reindex_all :
    R.take.comp (expand (U.reindex R).f) = P.take.comp (expand U.f) := by
  change R.take.comp (expand (through U.f (strictEdge (identical X) P.r R.r))) = _
  rw [Anchor.bar,← LinearMap.comp_assoc,P.strict_read R (identical X)]
  rfl

#print axioms identical
#print axioms Up.reindex
#print axioms Up.reindex_mark
#print axioms Up.reindex_all
end HigherReconstruction.HHPrimitive.Anchor.Local
end
