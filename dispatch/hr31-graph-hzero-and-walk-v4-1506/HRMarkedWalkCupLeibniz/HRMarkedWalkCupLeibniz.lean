import HigherReconstruction.HRMarkedWalkCupReads
import HigherReconstruction.DiagonalSignedCycles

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

def auditWalkDefect {S : Type w} {L₀ : Table.{u,v,w} k S}
    (f : TermsAt L₀ (p+1)) : TermsAt L₀ ((p+1)+1) :=
  fun {a b n} w e =>
    rhs f w (by omega) -
      ((show w.deg+(p+1)+1=n by omega) ▸ ((L₀.hom a b).d (w.deg+(p+1)) (f w rfl)))

-- Use the generic Table universe, not an unbound max universe in
-- a proof of the output degree.
private def auditCupGenericShifted {S : Type w} {L₀ : Table.{u,v,w} k S}
    (f : TermsAt L₀ (p+1)) (g : TermsAt L₀ (q+1)) : TermsAt L₀ ((p+q+1)+1) :=
  fun {_ _ n'} w h => auditWalkCup (k:=k) (L:=L₀) (r:=p+1) (s:=q+1) f g w (n:=n')
    (by omega)

variable {N}

theorem Reads.audit_walk_defect {f₀ : TermsAt B (p+1)} {F₀ : Co k A}
    (jf : Reads N f₀ F₀) :
    Reads (p:=p+1) N (auditWalkDefect (k:=k) (L₀:=B) (p:=p) f₀)
      (Ordered.defect D p F₀) := by
  intro a b n w e
  have ee : w.deg+(p+1)+1=n := by omega
  cases ee
  exact jf.defect w rfl

theorem Reads.audit_weight {f₀ : TermsAt B (p+1)} {F₀ : Co k A}
    (jf : Reads N f₀ F₀) : Ordered.Weight g p F₀ := by
  intro w
  have hz := Frame.grade N (f₀ (glyphs N w) rfl)
  have hj := jf (glyphs N w) rfl
  rw [hj,spell_glyphs,glyphs_deg] at hz
  simpa only [show degree g w+(p+1)-1=degree g w+p by omega] using hz

theorem Reads.audit_walk_cup_leibniz {f₀ : TermsAt B (p+1)} {h₀ : TermsAt B (q+1)}
    {F₀ G₀ : Co k A} (jf : Reads N f₀ F₀) (jh : Reads N h₀ G₀)
    (w : Walk B x y) (_e : w.deg+((p+q+1)+1)+1=n) :
    auditWalkDefect (k:=k) (L₀:=B) (p:=p+q+1)
        (auditCupGenericShifted (k:=k) (L₀:=B) (p:=p) (q:=q) f₀ h₀) w (n:=n) (show w.deg+(((p+q+1)+1)+1)=n by omega) =
      auditCupGenericShifted (k:=k) (L₀:=B) (p:=p+1) (q:=q)
        (auditWalkDefect (k:=k) (L₀:=B) (p:=p) f₀) h₀ w (n:=n) (show w.deg+(((p+1)+q+1)+1)=n by omega) +
        koszulSign k (p+1) • auditCupGenericShifted (k:=k) (L₀:=B) (p:=p) (q:=q+1)
          f₀ (auditWalkDefect (k:=k) (L₀:=B) (p:=q) h₀) w (n:=n) (show w.deg+((p+(q+1)+1)+1)=n by omega) := by
  apply Frame.injective N n
  rw [map_add,map_smul]
  have eL : w.deg+(((p+q+1)+1)+1)=n := by omega
  have eR₁ : w.deg+(((p+1)+q+1)+1)=n := by omega
  have eR₂ : w.deg+((p+(q+1)+1)+1)=n := by omega
  have J : Reads (p:=p+1) N
      (auditWalkDefect (k:=k) (L₀:=B) (p:=p) f₀) (Ordered.defect D p F₀) := by
    intro a b n' v d
    exact (Reads.audit_walk_defect (k:=k) (p:=p) jf) v d
  have H : Reads (p:=q+1) N
      (auditWalkDefect (k:=k) (L₀:=B) (p:=q) h₀) (Ordered.defect D q G₀) := by
    intro a b n' v d
    exact (Reads.audit_walk_defect (k:=k) (p:=q) jh) v d
  calc
    _ = Ordered.defect D (p+q+1) (NativeCup.auditTensorCup D (q+1) F₀ G₀) (spell N w) :=
      (Reads.audit_walk_defect (k:=k) (p:=p+q+1)
        (Reads.audit_walk_cup (k:=k) (p:=p) (q:=q) jf jh)) w eL
    _ = (NativeCup.auditTensorCup D (q+1) (Ordered.defect D p F₀) G₀ +
        koszulSign k (p+1) • NativeCup.auditTensorCup D (q+1+1) F₀ (Ordered.defect D q G₀))
          (spell N w) :=
      LinearMap.congr_fun (NativeCup.audit_ordered_defect_cup D (Reads.audit_weight jf)
        (Reads.audit_weight jh)) (spell N w)
    _ = _ := by
      simp only [LinearMap.add_apply,LinearMap.smul_apply]
      exact congrArg₂ (·+·)
        (((Reads.audit_walk_cup (k:=k) (p:=p+1) (q:=q) J jh) w eR₁).symm)
        (congrArg (fun z => koszulSign k (p+1) • z)
          (((Reads.audit_walk_cup (k:=k) (p:=p) (q:=q+1) jf H) w eR₂).symm))

variable (N)

/-- A product cycle on the original one-object Frame, in arbitrary
degrees. This uses native closedness, not an abstract P₀ operation. -/
def auditWalkCupCycle (c : Walk.Cycle B (p+1)) (d : Walk.Cycle B (q+1)) :
    Walk.Cycle B ((p+q+1)+1) := by
  let f₁ : TermsAt B ((p+q+1)+1) := fun {_ _ n'} w e =>
    auditCupGenericShifted (k:=k) (L₀:=B) (p:=p) (q:=q) c.terms d.terms w (n:=n') e
  let raw := NativeCup.auditTensorCup D (q+1)
    (symbol (toBar N (p:=p) c)) (symbol (toBar N (p:=q) d))
  have R : Reads (p:=p+q+1) N (@f₁) raw := by
    intro a b n' w e
    exact (Reads.audit_walk_cup (k:=k) (p:=p) (q:=q)
      (toBar_reads N (p:=p) c) (toBar_reads N (p:=q) d)) w e
  have hraw : Ordered.defect D (p+q+1) raw = 0 := by
    change Ordered.defect D (p+q+1) (NativeCup.auditTensorCup D (q+1)
      (symbol (toBar N (p:=p) c)) (symbol (toBar N (p:=q) d))) = 0
    rw [NativeCup.audit_ordered_defect_cup D (weighted (toBar N (p:=p) c))
      (weighted (toBar N (p:=q) d)),symbol_closed (toBar N (p:=p) c),
        symbol_closed (toBar N (p:=q) d)]
    simp only [NativeCup.auditTensorCup,LinearMap.zero_comp,conv_zero_left,conv_zero_right,
      smul_zero,add_zero]
  refine ⟨@f₁,Reads.linear (f:=@f₁) (@R),?_⟩
  intro a b n' w e
  exact ((Reads.closed_iff (f:=@f₁) (@R)).mpr hraw) w e

#print axioms Reads.audit_walk_defect
#print axioms Reads.audit_weight
#print axioms Reads.audit_walk_cup_leibniz
#print axioms auditWalkCupCycle
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
