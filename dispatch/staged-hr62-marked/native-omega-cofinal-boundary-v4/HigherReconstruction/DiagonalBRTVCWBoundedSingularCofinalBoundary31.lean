import HigherReconstruction.DiagonalBRTVCWBoundedSingularCofinal31

/-! A representative of the original singular Yoneda H class that is
zero in the actual direct limit becomes a boundary at a later actual
finite Ω-stage. The primitive itself is represented at a finite stage
and its equality with the cycle is checked using the actual kernels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularHom

open DiagonalClasses (H cycles cls cls_eq exacts onCycles onH onH_cls)
open DiagonalEnriched (boundary_at)
open BoundedSingularStage (Carrier)
open BoundedSingularStageComplex (stageComplex stageChain stageDifferential)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (A B : BoundedCoh R)

theorem cofinalH_zero31 (q : ℤ) (s : ℕ) (x : H (stageComplex k A B s) (q+1))
    (hx : onH (ofStage k A B s) (q+1) x = 0) :
    ∃ (t : ℕ) (hst : s ≤ t), onH (riseChain31 k A B hst) (q+1) x = 0 := by
  let D := cochain k A B
  obtain ⟨a,rfl⟩ := (exacts (stageComplex k A B s) (q+1)).mkQ_surjective x
  change onH (ofStage k A B s) (q+1) (cls (stageComplex k A B s) (q+1) a) = 0 at hx
  rw [onH_cls] at hx
  have hx' : cls D (q+1) (onCycles (ofStage k A B s) (q+1) a) = cls D (q+1) 0 :=
    hx.trans (map_zero _).symm
  have hbd := (cls_eq (onCycles (ofStage k A B s) (q+1) a) 0).1 hx'
  change j k A B (q+1) s a.val - 0 ∈ DiagonalEnriched.boundaries D (q+1) at hbd
  rw [sub_zero] at hbd
  obtain ⟨y,hy⟩ := (boundary_at (D:=D) (n:=q) (j k A B (q+1) s a.val)).1 hbd
  obtain ⟨u,b,hb⟩ := Module.DirectLimit.exists_of y
  have hread : j k A B q u b = y := hb
  let w := max s u
  have hsw : s ≤ w := le_max_left s u
  have huw : u ≤ w := le_max_right s u
  let aw : Carrier k A B w (q+1) := rise k A B (q+1) s w hsw a.val
  let bw : Carrier k A B w q := rise k A B q u w huw b
  have heq : j k A B (q+1) w (aw - stageDifferential k (A:=A) (B:=B) q w bw) = 0 := by
    rw [map_sub]
    change j k A B (q+1) w (rise k A B (q+1) s w hsw a.val) -
      j k A B (q+1) w ((stageComplex k A B w).d q bw) = 0
    rw [j_rise31, ← differential_j]
    have hbw : j k A B q w bw = y := (j_rise31 k A B q huw b).trans hread
    have hy' : differential k A B q y = j k A B (q+1) s a.val := hy
    rw [hbw, hy', sub_self]
  obtain ⟨t,hwt,ht⟩ := j_zero_exact31 k A B (q+1) heq
  let hst : s ≤ t := hsw.trans hwt
  let bt : Carrier k A B t q := rise k A B q w t hwt bw
  have hrise : rise k A B (q+1) w t hwt aw = rise k A B (q+1) s t hst a.val :=
    GenericDiagram.rise_comp k (fun n => (stageChain k A B n).app (q+1)) hsw hwt a.val
  have hdiff : rise k A B (q+1) w t hwt (stageDifferential k (A:=A) (B:=B) q w bw) =
      stageDifferential k (A:=A) (B:=B) q t bt :=
    ((riseChain31 k A B hwt).comm q bw).symm
  rw [map_sub, hrise, hdiff] at ht
  have hbd' : rise k A B (q+1) s t hst a.val ∈
      DiagonalEnriched.boundaries (stageComplex k A B t) (q+1) :=
    (boundary_at (D:=stageComplex k A B t) (n:=q) _).2 ⟨bt,(sub_eq_zero.mp ht).symm⟩
  refine ⟨t,hst,?_⟩
  change onH (riseChain31 k A B hst) (q+1) (cls (stageComplex k A B s) (q+1) a) = 0
  rw [onH_cls, ← (cls (stageComplex k A B t) (q+1)).map_zero]
  apply (cls_eq _ _).2
  change rise k A B (q+1) s t hst a.val - 0 ∈
    DiagonalEnriched.boundaries (stageComplex k A B t) (q+1)
  rwa [sub_zero]

theorem cofinalH_advance31 (q : ℤ) {s t : ℕ} (h : s ≤ t)
    (a : H (stageComplex k A B s) q) :
    onH (ofStage k A B t) q (onH (riseChain31 k A B h) q a) = onH (ofStage k A B s) q a := by
  obtain ⟨x,rfl⟩ := (exacts (stageComplex k A B s) q).mkQ_surjective a
  change onH (ofStage k A B t) q
      (onH (riseChain31 k A B h) q (cls (stageComplex k A B s) q x)) =
    onH (ofStage k A B s) q (cls (stageComplex k A B s) q x)
  simp only [onH_cls]
  apply congrArg (cls (cochain k A B) q)
  exact Subtype.ext (j_rise31 k A B q h x.val)

#print axioms cofinalH_zero31
#print axioms cofinalH_advance31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularHom
end
