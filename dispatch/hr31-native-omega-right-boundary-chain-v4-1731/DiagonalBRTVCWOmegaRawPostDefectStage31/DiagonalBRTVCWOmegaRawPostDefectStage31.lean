import HigherReconstruction.DiagonalBRTVCWBoundedSingularPostTransition31
import HigherReconstruction.DiagonalBRTVCWOmegaTargetShiftFixed31

/-! Literal degree-zero ordinary postcomposition of a family that need
not be closed. Its exterior faces and prepend are still natural. The
failure to commute with the internal differential is exactly its
given degree+1 ordinary defect, with the actual Ω-stage sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaRawPostFamily31

open DiagonalTower (Chain)
open BoundedCoh (shiftOne31 castComponent)
open BoundedSingularStage (Carrier idx stageCast transitionStage transition_index)
open BoundedSingularInternal (move move_refl postD preCast post_idx pre_idx internalStage internalStage_apply)
open BoundedSingularExterior (exteriorStage exteriorCast exterior_index)
open BoundedSingularStageComplex (stageDifferential)
open BoundedOmegaDifferential (omegaD)
open GenericTensorDescend (coface)
open GenericRaw (prepend eps)
open OmegaCofaceNaturality (coface_post_stage prepend_post_stage)
open OmegaTargetShift31 (targetShiftTerm31 shiftTargetLinear31 shiftTargetUnsigned31 shiftTargetRows31)
open BoundedSingularPostStage (postStage31 postStageLinear31 postTerm31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

abbrev Family0 (B C : BoundedCoh R) := ∀ i : ℤ, B.cochain.X i →ₗ[R] C.cochain.X i

def termMap31 (g : Family0 B C) (t : ℕ) (i : ℤ) :
    stage k (B.term i) t →ₗ[k] stage k (C.term i) t :=
  atStage k (M:=B.term i) (N:=C.term i) t (g i)

theorem termMap_move31 (g : Family0 B C) (t : ℕ) {i j : ℤ} (h : i=j)
    (x : stage k (B.term i) t) :
    termMap31 k (B:=B) (C:=C) g t j (move k B t h x) =
      move k C t h (termMap31 k (B:=B) (C:=C) g t i x) := by
  cases h
  simp only [move_refl, LinearMap.id_apply]

def rawPostStage31 (g : Family0 B C) (q : ℤ) (t : ℕ)
    (a : Carrier k A B t q) : Carrier k A C t q :=
  fun p i => (termMap31 k (B:=B) (C:=C) g t (idx q p t i)).comp (a p i)

def rawPostLinear31 (g : Family0 B C) (q : ℤ) (t : ℕ) :
    Carrier k A B t q →ₗ[k] Carrier k A C t q where
  toFun := rawPostStage31 k (A:=A) (B:=B) (C:=C) g q t
  map_add' a b := by
    funext p i
    apply LinearMap.ext
    intro x
    exact (termMap31 k (B:=B) (C:=C) g t (idx q p t i)).map_add (a p i x) (b p i x)
  map_smul' c a := by
    funext p i
    apply LinearMap.ext
    intro x
    exact (termMap31 k (B:=B) (C:=C) g t (idx q p t i)).map_smul c (a p i x)

private theorem exteriorCast_comm31 (g : Family0 B C)
    (q : ℤ) (p t : ℕ) (i : ℤ) (x : stage k (B.term (idx q p t i)) t) :
    exteriorCast k C q p t i (termMap31 k (B:=B) (C:=C) g t (idx q p t i) x) =
      termMap31 k (B:=B) (C:=C) g t (idx (q+1) (p+1) t i) (exteriorCast k B q p t i x) :=
  (termMap_move31 k g t (exterior_index q p t i) x).symm

theorem rawPost_exterior31 (g : Family0 B C) (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    exteriorStage k (A:=A) (B:=C) q t (rawPostStage31 k (A:=A) (B:=B) (C:=C) g q t a) =
      rawPostStage31 k (A:=A) (B:=B) (C:=C) g (q+1) t (exteriorStage k (A:=A) (B:=B) q t a) := by
  funext p i
  cases p with
  | zero => simp only [exteriorStage,rawPostStage31,LinearMap.comp_zero]
  | succ p =>
    apply LinearMap.ext
    intro x
    simp only [exteriorStage,rawPostStage31,LinearMap.comp_apply,LinearMap.smul_apply,
      map_smul,termMap31,coface_post_stage]
    exact congrArg (fun z => BoundedExterior.exteriorSign k q • z)
      (exteriorCast_comm31 k g q p t i
        (coface k R (A.term i) (N:=B.term (idx q p t i)) p t (a p i) x))

theorem rawPost_transition31 (g : Family0 B C) (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    transitionStage k (A:=A) (B:=C) q t (rawPostStage31 k (A:=A) (B:=B) (C:=C) g q t a) =
      rawPostStage31 k (A:=A) (B:=B) (C:=C) g q (t+1) (transitionStage k (A:=A) (B:=B) q t a) := by
  funext p i
  cases p with
  | zero => simp only [transitionStage,rawPostStage31,LinearMap.comp_zero]
  | succ p =>
    apply LinearMap.ext
    intro x
    simp only [transitionStage,rawPostStage31,termMap31,prepend_post_stage,
      LinearMap.comp_apply,LinearMap.smul_apply,map_smul]
    exact congrArg (fun z => BoundedExterior.exteriorSign k q • z)
      ((termMap_move31 k g (t+1) (transition_index q p t i)
        (prepend k (M:=A.term i) (N:=B.term (idx q p t i)) p t (a p i) x)).symm)

def DefectEq31 (g : Family0 B C) (h : Chain B.cochain (shiftOne31 C).cochain) : Prop :=
  ∀ (j : ℤ) (x : B.cochain.X j),
    C.cochain.d j (g j x) - g (j+1) (B.cochain.d j x) = h.app j x

private theorem omegaD_term_defect31 (g : Family0 B C) (h : Chain B.cochain (shiftOne31 C).cochain)
    (hh : DefectEq31 g h) (t : ℕ) (j : ℤ) (x : stage k (B.term j) t) :
    omegaD k C t j (termMap31 k (B:=B) (C:=C) g t j x) -
      termMap31 k (B:=B) (C:=C) g t (j+1) (omegaD k B t j x) =
      eps k t • postTerm31 k (B:=B) (C:=shiftOne31 C) h t j x := by
  have h0 : (C.cochain.d j).comp (g j) - (g (j+1)).comp (B.cochain.d j) = h.app j :=
    LinearMap.ext (hh j)
  have h1 := congrArg (atStage k (M:=B.term j) (N:=C.term (j+1)) t) h0
  have hin := atStage_comp k (M:=B.term j) (N:=C.term j) (T:=C.term (j+1))
    t (g j) (C.cochain.d j)
  have hout := atStage_comp k (M:=B.term j) (N:=B.term (j+1)) (T:=C.term (j+1))
    t (B.cochain.d j) (g (j+1))
  rw [map_sub,hin,hout] at h1
  simp only [omegaD,LinearMap.smul_apply,map_smul,←smul_sub]
  exact congrArg (fun y : stage k (C.term (j+1)) t => eps k t • y) (LinearMap.congr_fun h1 x)

private theorem postD_defect31 (g : Family0 B C) (h : Chain B.cochain (shiftOne31 C).cochain)
    (hh : DefectEq31 g h) (q : ℤ) (p t : ℕ) (i : ℤ) (x : stage k (B.term (idx q p t i)) t) :
    postD k C q p t i (termMap31 k (B:=B) (C:=C) g t (idx q p t i) x) -
        termMap31 k (B:=B) (C:=C) g t (idx (q+1) p t i) (postD k B q p t i x) =
      eps k t • targetShiftTerm31 k C q p t i
        (postTerm31 k (B:=B) (C:=shiftOne31 C) h t (idx q p t i) x) := by
  let j := idx q p t i
  let e := post_idx q p t i
  change move k C t e (omegaD k C t j (termMap31 k (B:=B) (C:=C) g t j x)) -
    termMap31 k (B:=B) (C:=C) g t (idx (q+1) p t i) (move k B t e (omegaD k B t j x)) = _
  rw [termMap_move31, ← map_sub, omegaD_term_defect31 k g h hh, map_smul]
  rfl

private theorem preCast_comm31 (g : Family0 B C) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (B.term (idx q p t (i+1))) t) :
    preCast k C q p t i (termMap31 k (B:=B) (C:=C) g t (idx q p t (i+1)) x) =
      termMap31 k (B:=B) (C:=C) g t (idx (q+1) p t i) (preCast k B q p t i x) :=
  (termMap_move31 k g t (pre_idx q p t i) x).symm

theorem rawPost_internal_defect31 (g : Family0 B C) (h : Chain B.cochain (shiftOne31 C).cochain)
    (hh : DefectEq31 g h) (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    internalStage k (A:=A) (B:=C) q t (rawPostStage31 k (A:=A) (B:=B) (C:=C) g q t a) -
        rawPostStage31 k (A:=A) (B:=B) (C:=C) g (q+1) t (internalStage k (A:=A) (B:=B) q t a) =
      shiftTargetLinear31 k A C q t (postStage31 k (A:=A) (B:=B) (C:=shiftOne31 C) h q t a) := by
  funext p i
  apply LinearMap.ext
  intro x
  simp only [Pi.sub_apply,LinearMap.sub_apply,rawPostStage31,internalStage_apply,LinearMap.comp_apply,map_sub,
    map_smul,preCast_comm31,shiftTargetLinear31,LinearMap.smul_apply,shiftTargetUnsigned31]
  calc
    _ = postD k C q p t i (termMap31 k (B:=B) (C:=C) g t (idx q p t i) (a p i x)) -
      termMap31 k (B:=B) (C:=C) g t (idx (q+1) p t i) (postD k B q p t i (a p i x)) := by abel
    _ = _ := postD_defect31 k g h hh q p t i (a p i x)

theorem rawPost_total_defect31 (g : Family0 B C) (h : Chain B.cochain (shiftOne31 C).cochain)
    (hh : DefectEq31 g h) (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    stageDifferential k (A:=A) (B:=C) q t (rawPostLinear31 k (A:=A) (B:=B) (C:=C) g q t a) -
        rawPostLinear31 k (A:=A) (B:=B) (C:=C) g (q+1) t (stageDifferential k (A:=A) (B:=B) q t a) =
      shiftTargetLinear31 k A C q t (postStageLinear31 k (A:=A) (B:=B) (C:=shiftOne31 C) h q t a) := by
  change
    (internalStage k (A:=A) (B:=C) q t (rawPostStage31 k (A:=A) (B:=B) (C:=C) g q t a) +
       exteriorStage k (A:=A) (B:=C) q t (rawPostStage31 k (A:=A) (B:=B) (C:=C) g q t a)) -
      rawPostLinear31 k (A:=A) (B:=B) (C:=C) g (q+1) t
        (internalStage k (A:=A) (B:=B) q t a + exteriorStage k (A:=A) (B:=B) q t a) =
    shiftTargetLinear31 k A C q t (postStage31 k (A:=A) (B:=B) (C:=shiftOne31 C) h q t a)
  rw [rawPost_exterior31,map_add]
  calc
    _ = internalStage k (A:=A) (B:=C) q t (rawPostStage31 k (A:=A) (B:=B) (C:=C) g q t a) -
        rawPostStage31 k (A:=A) (B:=B) (C:=C) g (q+1) t (internalStage k (A:=A) (B:=B) q t a) := by
      let u := internalStage k (A:=A) (B:=C) q t (rawPostStage31 k (A:=A) (B:=B) (C:=C) g q t a)
      let v := rawPostStage31 k (A:=A) (B:=B) (C:=C) g (q+1) t (exteriorStage k (A:=A) (B:=B) q t a)
      let w := rawPostStage31 k (A:=A) (B:=B) (C:=C) g (q+1) t (internalStage k (A:=A) (B:=B) q t a)
      change (u + v) - (w + v) = u - w
      abel
    _ = _ := rawPost_internal_defect31 k g h hh q t a

#print axioms rawPost_exterior31
#print axioms rawPost_transition31
#print axioms rawPost_internal_defect31
#print axioms rawPost_total_defect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaRawPostFamily31
end
