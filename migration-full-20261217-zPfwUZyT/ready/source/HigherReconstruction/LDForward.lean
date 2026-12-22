import HigherReconstruction.LDPush

/-! No supplied strict-edge bar, no independent bar comparison along a
strict arrow, and no identification of extraneous cycle quotients. -/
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

variable {F : ∀ X : Live k, Frame X} {P : Coordinates X} {R : Coordinates Y}
  (e : Edge X.val Y.val) (U : Up P (F X)) (V : Down R (F Y))

def forwardMove :
    Move F (transport F (X:=X) (Y:=Y) ((Zigzag.nil X.val).fwd e)) :=
  through_dg_edge (X:=X) (Y:=Y) (F:=F) e P.r R.r P.actual_unit R.actual_unit
    U.f V.f U.strict V.strict P.w R.w U.grade (P.strict_grade R e) V.grade
    U.chain (P.strict_chain R e) V.chain
    (Total Y) (incl R.r) (quotient Y) ((push (X:=X) (Y:=Y) e).comp (lift U.s (F X)))
    (by rw [← LinearMap.comp_assoc,push_read,LinearMap.comp_assoc,U.lift_read])
    (by rw [← LinearMap.comp_assoc,push_class,LinearMap.comp_assoc,lift_class U.s (F X) U.mark])
    (on_inputs R.r V.f V.read)

theorem moved :
    (forwardMove e U V).f = through (through U.f (strictEdge e P.r R.r)) V.f := rfl

theorem forward_single (j : (F X).I) (n : ℤ) :
    (F Y).mark ((forwardMove e U V).f [j]) n =
      e.equiv n ((F X).mark (Finsupp.single j 1) n) := by
  rw [← unary_single (forwardMove e U V).f j,(forwardMove e U V).unary_eq]
  simp [transport,Zigzag.equiv_fwd,Zigzag.equiv_nil]

#print axioms forwardMove
#print axioms moved
#print axioms forward_single
end HigherReconstruction.HHPrimitive.Anchor.Local
end
