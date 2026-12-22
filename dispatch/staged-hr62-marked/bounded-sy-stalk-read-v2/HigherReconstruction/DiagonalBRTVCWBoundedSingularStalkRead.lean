import HigherReconstruction.DiagonalBRTVCWBoundedSingularExterior
import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded
import HigherReconstruction.DiagonalBRTVCWOmegaPrependNaturality

/-! Exact row readback from the true full Ω-stage to the original
normalized stalk rows. The retained arity is p=q+t. Both exterior
coface and signed transition commute with reading this literal row. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStalkRead
open DiagonalTower (Chain)
open BoundedCoh (target_eq castComponent)
open StalkBounded (object)
open BoundedSingularStage (Carrier idx displaced_eq transitionStage stageCast transition_index)
open BoundedSingularExterior (exteriorStage exteriorCast exterior_index)
open BoundedExterior (exteriorSign)
open GenericTensorDescend (coface)
open GenericRaw (RowAt)
open OmegaCofaceNaturality (coface_post_stage prepend_post_stage)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

private theorem kept_idx (q : ℤ) (p t : ℕ) (h : q + (t : ℤ) = (p : ℤ)) :
    idx q p t 0 = 0 := by
  simp only [idx, target_eq, displaced_eq, zero_add]
  omega

private def move (N : Coh R) (t : ℕ) {i j : ℤ} (h : i = j) :
    stage k ((object N).term i) t →ₗ[k] stage k ((object N).term j) t :=
  atStage k (M:=(object N).term i) (N:=(object N).term j) t (castComponent (object N) h)

private theorem move_refl (N : Coh R) (t : ℕ) (i : ℤ) :
    move k N t (rfl : i = i) = LinearMap.id := atStage_id k (M:=(object N).term i) t

private theorem move_comp (N : Coh R) (t : ℕ) {i j l : ℤ}
    (h : i = j) (h' : j = l) (x : stage k ((object N).term i) t) :
    move k N t h' (move k N t h x) = move k N t (h.trans h') x := by
  cases h
  cases h'
  simp only [move_refl, LinearMap.id_apply]

def rowRead (q : ℤ) (p t : ℕ) (h : q + (t : ℤ) = (p : ℤ)) :
    Carrier k (object M) (object N) t q →ₗ[k] RowAt k M N p t where
  toFun a := (move k N t (kept_idx q p t h)).comp (a p 0)
  map_add' _ _ := by
    simp only [Pi.add_apply, LinearMap.comp_add]
  map_smul' c a := by
    simp only [Pi.smul_apply, LinearMap.comp_smul]
    rfl

theorem rowRead_theta_first (f : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    rowRead k (M:=M) (N:=N) 0 0 0 (by omega)
      (BoundedTheta.thetaChain k (A:=object M) (B:=object N) f) = StalkComplex.thetaZero k f :=
  LinearMap.ext fun _ => rfl

/-- The exact old raw transition on the one retained stalk row. -/
theorem rowRead_transition (q : ℤ) (p t : ℕ) (h : q + (t : ℤ) = (p : ℤ))
    (h' : q + ((t+1 : ℕ) : ℤ) = ((p+1 : ℕ) : ℤ)) (a : Carrier k (object M) (object N) t q) :
    rowRead k (M:=M) (N:=N) q (p+1) (t+1) h' (transitionStage k q t a) =
      exteriorSign k q • GenericRaw.prepend k p t (rowRead k (M:=M) (N:=N) q p t h a) := by
  change (move k N (t+1) (kept_idx q (p+1) (t+1) h')).comp
      (exteriorSign k q • (stageCast k (object N) q p t 0).comp (GenericRaw.prepend k p t (a p 0))) =
    exteriorSign k q • GenericRaw.prepend k p t ((move k N t (kept_idx q p t h)).comp (a p 0))
  rw [show move k N t (kept_idx q p t h) =
      atStage k (M:=(object N).term (idx q p t 0)) (N:=(object N).term 0) t
        (castComponent (object N) (kept_idx q p t h)) from rfl, prepend_post_stage, LinearMap.comp_smul]
  apply congrArg (fun u => exteriorSign k q • u)
  apply LinearMap.ext
  intro x
  change move k N (t+1) (kept_idx q (p+1) (t+1) h')
      (move k N (t+1) (transition_index q p t 0) (GenericRaw.prepend k p t (a p 0) x)) =
    move k N (t+1) (kept_idx q p t h) (GenericRaw.prepend k p t (a p 0) x)
  simp only [move_comp]

theorem rowRead_exterior (q : ℤ) (p t : ℕ) (h : q + (t : ℤ) = (p : ℤ))
    (h' : (q+1) + (t : ℤ) = ((p+1 : ℕ) : ℤ)) (a : Carrier k (object M) (object N) t q) :
    rowRead k (M:=M) (N:=N) (q+1) (p+1) t h' (exteriorStage k q t a) =
      exteriorSign k q • coface k R M p t (rowRead k (M:=M) (N:=N) q p t h a) := by
  change (move k N t (kept_idx (q+1) (p+1) t h')).comp
      (exteriorSign k q • (exteriorCast k (object N) q p t 0).comp (coface k R M p t (a p 0))) =
    exteriorSign k q • coface k R M p t ((move k N t (kept_idx q p t h)).comp (a p 0))
  rw [show move k N t (kept_idx q p t h) =
      atStage k (M:=(object N).term (idx q p t 0)) (N:=(object N).term 0) t
        (castComponent (object N) (kept_idx q p t h)) from rfl, coface_post_stage, LinearMap.comp_smul]
  apply congrArg (fun u => exteriorSign k q • u)
  apply LinearMap.ext
  intro x
  change move k N t (kept_idx (q+1) (p+1) t h')
      (move k N t (exterior_index q p t 0) (coface k R M p t (a p 0) x)) =
    move k N t (kept_idx q p t h) (coface k R M p t (a p 0) x)
  simp only [move_comp]

#print axioms rowRead_theta_first
#print axioms rowRead_transition
#print axioms rowRead_exterior
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStalkRead
end
