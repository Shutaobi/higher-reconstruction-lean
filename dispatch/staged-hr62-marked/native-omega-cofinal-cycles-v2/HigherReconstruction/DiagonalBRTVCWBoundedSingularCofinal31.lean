import HigherReconstruction.DiagonalBRTVCWBoundedSingularHom

/-! Cofinal cycle representatives in the actual full singular Yoneda
direct limit. If a limit class is closed, its representative becomes
closed at an actual finite Ω-stage, not necessarily its initial stage.
No transition is assumed injective. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularHom
open DiagonalTower (Chain)
open DiagonalClasses (H cycles onCycles cls exacts onH onH_cls)
open BoundedSingularStage (Carrier)
open BoundedSingularStageComplex (stageComplex stageChain)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (A B : BoundedCoh R)

private local instance signedDirected31 (q : ℤ) :
    DirectedSystem (fun t => Carrier k A B t q) (fun s t h => rise k A B q s t h) where
  map_self := by
    intro i x
    exact GenericDiagram.along_self k (fun t => (stageChain k A B t).app q) i x
  map_map := by
    intro l t s h h' x
    exact GenericDiagram.rise_comp k (fun n => (stageChain k A B n).app q) h h' x

def riseChain31 {s t : ℕ} (h : s ≤ t) : Chain (stageComplex k A B s) (stageComplex k A B t) where
  app q := rise k A B q s t h
  comm q x := LinearMap.congr_fun (differential_natural k A B q s t h) x

theorem j_rise31 (q : ℤ) {s t : ℕ} (h : s ≤ t) (x : Carrier k A B s q) :
    j k A B q t (rise k A B q s t h x) = j k A B q s x :=
  Module.DirectLimit.of_f

theorem j_zero_exact31 (q : ℤ) {s : ℕ} {x : Carrier k A B s q}
    (h : j k A B q s x = 0) :
    ∃ (t : ℕ) (hst : s ≤ t), rise k A B q s t hst x = 0 := by
  letI : DirectedSystem (fun i => (stageComplex k A B i).X q)
      (fun a b h => rise k A B q a b h) := signedDirected31 k A B q
  exact Module.DirectLimit.of.zero_exact h

theorem cofinalCycle31 (q : ℤ) (N : ℕ) (a : cycles (cochain k A B) q) :
    ∃ t : ℕ, N ≤ t ∧ ∃ z : cycles (stageComplex k A B t) q,
      onCycles (ofStage k A B t) q z = a := by
  obtain ⟨s, x, hx⟩ := Module.DirectLimit.exists_of a.val
  have hRead : j k A B q s x = a.val := hx
  have hd : j k A B (q+1) s ((stageComplex k A B s).d q x) = 0 := by
    rw [← differential_j, hRead]
    exact a.property
  obtain ⟨v,hsv,hv⟩ := j_zero_exact31 k A B (q+1) hd
  let w := max v N
  have hvw : v ≤ w := le_max_left v N
  let y := rise k A B q s v hsv x
  have hy : (stageComplex k A B v).d q y = 0 :=
    ((riseChain31 k A B hsv).comm q x).trans hv
  let z := rise k A B q v w hvw y
  have hz : (stageComplex k A B w).d q z = 0 :=
    ((riseChain31 k A B hvw).comm q y).trans (hy ▸ map_zero _)
  refine ⟨w, le_max_right v N, ⟨z,hz⟩, Subtype.ext ?_⟩
  change j k A B q w z = a.val
  exact (j_rise31 k A B q hvw y).trans ((j_rise31 k A B q hsv x).trans hRead)

theorem cofinalH31 (q : ℤ) (N : ℕ) (a : H (cochain k A B) q) :
    ∃ t : ℕ, N ≤ t ∧ ∃ z : H (stageComplex k A B t) q,
      onH (ofStage k A B t) q z = a := by
  obtain ⟨a,rfl⟩ := (exacts (cochain k A B) q).mkQ_surjective a
  obtain ⟨t,ht,z,hz⟩ := cofinalCycle31 k A B q N a
  refine ⟨t,ht,cls (stageComplex k A B t) q z, ?_⟩
  rw [onH_cls, hz]

#print axioms riseChain31
#print axioms j_zero_exact31
#print axioms cofinalCycle31
#print axioms cofinalH31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularHom
end
