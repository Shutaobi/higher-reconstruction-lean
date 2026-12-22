import HigherReconstruction.HRMarkedWalkCupReads

/-!
# The same Walk differential and the literal cup

This is the existing signed rhs minus the differential of the output;
it is not a new model of Hochschild cohomology. Both cup terms are
read through the actual homogeneous MatrixBar Frame and use exactly
the same raw tensor differential. Nothing is inferred about P₀.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch

universe u v w
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
  {p q n : ℤ} {x y : Unit}
local notation "B" => (Table.single U)
set_option maxHeartbeats 1700000
set_option maxRecDepth 6200

def auditWalkDefect {S : Type w} {L₀ : Table.{u,max u v,w} k S}
    (f : TermsAt L₀ (p+1)) : TermsAt L₀ ((p+1)+1) :=
  fun {a b n} w e =>
    rhs f w (by omega) -
      ((show w.deg+(p+1)+1=n by omega) ▸ ((L₀.hom a b).d (w.deg+(p+1)) (f w rfl)))

variable {N} {F G : Co k A} {f : TermsAt B (p+1)} {h : TermsAt B (q+1)}
  (j : Reads N f F) (l : Reads N h G)

include j in
theorem Reads.audit_walk_defect :
    Reads (p:=p+1) N (auditWalkDefect f) (Ordered.defect D p F) := by
  intro a b n w e
  have ee : w.deg+(p+1)+1=n := by omega
  cases ee
  exact j.defect w rfl

include j in
theorem Reads.audit_weight : Ordered.Weight g p F := by
  intro w
  rw [← spell_glyphs N w,← j (glyphs N w) rfl,← glyphs_deg N w]
  have Hw := N.grade (f (glyphs N w) rfl)
  simpa only [show (glyphs N w).deg+(p+1)-1=(glyphs N w).deg+p by omega] using Hw

include j l in
theorem Reads.audit_walk_cup_leibniz (w : Walk B x y) (e : w.deg+((p+q+1)+1)+1=n) :
    auditWalkDefect (p:=p+q+1) (auditWalkCupShifted f h) w (by omega) =
      auditWalkCupShifted (p:=p+1) (q:=q) (auditWalkDefect f) h w (by omega) +
        koszulSign k (p+1) • auditWalkCupShifted (p:=p) (q:=q+1) f (auditWalkDefect h) w (by omega) := by
  apply N.injective n
  rw [map_add,map_smul]
  calc
    _ = Ordered.defect D (p+q+1) (NativeCup.auditTensorCup D (q+1) F G) (spell N w) :=
      (Reads.audit_walk_defect (Reads.audit_walk_cup j l)) w (by omega)
    _ = (NativeCup.auditTensorCup D (q+1) (Ordered.defect D p F) G +
        koszulSign k (p+1) • NativeCup.auditTensorCup D (q+1+1) F (Ordered.defect D q G)) (spell N w) :=
      LinearMap.congr_fun (NativeCup.audit_ordered_defect_cup D (Reads.audit_weight j)
        (Reads.audit_weight l)) (spell N w)
    _ = _ := by
      simp only [LinearMap.add_apply,LinearMap.smul_apply]
      exact congrArg₂ (·+·)
        (((Reads.audit_walk_cup (Reads.audit_walk_defect j) l) w (by omega)).symm)
        (congrArg (fun z => koszulSign k (p+1) • z)
          (((Reads.audit_walk_cup j (Reads.audit_walk_defect l)) w (by omega)).symm))

variable (N)

/-- A product cycle on the original one-object Frame, in arbitrary
degrees. This uses native closedness, not an abstract P₀ operation. -/
def auditWalkCupCycle (c : Walk.Cycle B (p+1)) (d : Walk.Cycle B (q+1)) :
    Walk.Cycle B ((p+q+1)+1) where
  terms := auditWalkCupShifted c.terms d.terms
  linear := Reads.linear (Reads.audit_walk_cup (toBar_reads N c) (toBar_reads N d))
  cycle := by
    apply (Reads.closed_iff (Reads.audit_walk_cup (toBar_reads N c) (toBar_reads N d))).mpr
    rw [NativeCup.audit_ordered_defect_cup D (weighted (toBar N c)) (weighted (toBar N d)),
      symbol_closed (toBar N c),symbol_closed (toBar N d)]
    simp only [NativeCup.auditTensorCup,LinearMap.zero_comp,conv_zero_left,conv_zero_right,
      smul_zero,add_zero]

#print axioms Reads.audit_walk_defect
#print axioms Reads.audit_weight
#print axioms Reads.audit_walk_cup_leibniz
#print axioms auditWalkCupCycle
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
