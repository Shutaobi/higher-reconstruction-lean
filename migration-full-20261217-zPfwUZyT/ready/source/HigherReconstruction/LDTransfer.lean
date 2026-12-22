import HigherReconstruction.LDEdge

/-! The two directions of the LH input. The sole middle operations
are the actual raw dg operations. These are on each graded live
vertex before restricting to a specific marked traversal. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {X Y : Live k}

structure Up (P : Coordinates X) (Q : Frame X) where
  s : ∀ n : ℤ, COS.H X.val n →ₗ[k] Cy X n
  mark : ∀ n x, (At.boundaries X.val.W X.val.d n).mkQ (s n x) = x
  f : List Q.I → Letters k P.I
  strict : Strict Q.unit P.u f
  grade : Graded Q.wt P.w f
  chain : (expand f).comp Q.d = P.differential.comp (expand f)
  read : ∀ a, f [a] = incl P.r (lift s Q (Finsupp.single a 1))

structure Down (P : Coordinates X) (R : Frame X) where
  f : List P.I → Letters k R.I
  strict : Strict P.u R.unit f
  grade : Graded P.w R.wt f
  chain : (expand f).comp P.differential = R.d.comp (expand f)
  read : ∀ n (z : Cy X n), unary f (P.r.symm z.val) =
      R.mark.symm (DFinsupp.single n ((At.boundaries X.val.W X.val.d n).mkQ z))

variable {P : Coordinates X} {Q R : Frame X}

theorem Up.lift_read (U : Up P Q) : (incl P.r).comp (lift U.s Q) = unary U.f := by
  apply Finsupp.lhom_ext
  intro a r
  rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by simp,
    map_smul,map_smul,LinearMap.comp_apply,unary_single,U.read]

def localPort (U : Up P Q) (V : Down P R) : Port Q R :=
  ⟨P.I,P.r,P.u,P.actual_unit,P.w,P.differential,U.s,U.mark,U.f,V.f,
    U.strict,V.strict,U.grade,V.grade,U.chain,V.chain,U.read,V.read⟩

theorem actual_compare (U : Up P Q) (V : Down P R) (a : Q.I) :
    (localPort U V).move.f [a] = R.mark.symm (Q.mark (Finsupp.single a 1)) :=
  (localPort U V).first a

#print axioms Up
#print axioms Down
#print axioms Up.lift_read
#print axioms localPort
#print axioms actual_compare
end HigherReconstruction.HHPrimitive.Anchor.Local
end
