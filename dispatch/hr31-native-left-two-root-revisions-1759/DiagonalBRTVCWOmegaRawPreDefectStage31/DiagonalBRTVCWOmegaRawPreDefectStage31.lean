import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryPlusOnePre31

/-! Actual right composition with an unclosed degree-zero native family.
Its coface and prepend are still natural, but its internal differential
carries the precise extra signed ordinary +1 action. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaRawPreFamily31

open DiagonalTower (Chain)
open BoundedCoh (shiftOne31)
open BoundedSingularStage (Carrier idx transitionStage transitionLinear)
open BoundedSingularStageComplex (stageDifferential)
open BoundedSingularInternal (internalStage internalStage_apply preCast postD)
open BoundedSingularExterior (exteriorStage)
open BoundedInternal (internalSign internalSign_exact)
open BoundedInternalSquare (sign_succ)
open BoundedExterior (exteriorSign)
open BoundedSourceTensor (sourceD)
open GenericRaw (RowAt eps eps_zero eps_succ)
open OmegaCofaceNaturality (coface_pre_stage)
open OmegaSourceShift31 (shiftSourceLinear31 preOrdinaryPlusOne_row31)
open BoundedSingularPreStage (pre)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

abbrev RawFamily0 (A B : BoundedCoh R) := ∀ i : ℤ, A.cochain.X i →ₗ[R] B.cochain.X i

def DefectPreEq31 (g : RawFamily0 A B) (h : Chain A.cochain (shiftOne31 B).cochain) : Prop :=
  ∀ (j : ℤ) (x : A.cochain.X j),
    B.cochain.d j (g j x) - g (j+1) (A.cochain.d j x) = h.app j x

def rawPreStage31 (g : RawFamily0 A B) (q : ℤ) (t : ℕ)
    (a : Carrier k B C t q) : Carrier k A C t q :=
  fun p i => (a p i).comp (atStage k (M:=A.term i) (N:=B.term i) p (g i))

def rawPreLinear31 (g : RawFamily0 A B) (q : ℤ) (t : ℕ) :
    Carrier k B C t q →ₗ[k] Carrier k A C t q where
  toFun := rawPreStage31 k (A:=A) (B:=B) (C:=C) g q t
  map_add' _ _ := by
    funext p i
    exact LinearMap.ext fun _ => rfl
  map_smul' _ _ := by
    funext p i
    exact LinearMap.ext fun _ => rfl

theorem rawPre_exterior31 (g : RawFamily0 A B) (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    exteriorStage k (A:=A) (B:=C) q t (rawPreStage31 k (A:=A) (B:=B) (C:=C) g q t a) =
      rawPreStage31 k (A:=A) (B:=B) (C:=C) g (q+1) t (exteriorStage k (A:=B) (B:=C) q t a) := by
  funext p i
  cases p with
  | zero => simp only [exteriorStage, rawPreStage31, LinearMap.zero_comp]
  | succ p =>
    apply LinearMap.ext
    intro x
    simp only [exteriorStage, rawPreStage31, LinearMap.comp_apply, LinearMap.smul_apply, coface_pre_stage]

private theorem prepend_pre_family31 {M N T : Coh R} (p t : ℕ) (f : M.M →ₗ[R] N.M)
    (a : RowAt k N T p t) :
    GenericRaw.prepend k (M:=M) (N:=T) p t (a.comp (atStage k (M:=M) (N:=N) p f)) =
      (GenericRaw.prepend k (M:=N) (N:=T) p t a).comp (atStage k (M:=M) (N:=N) (p+1) f) := by
  apply GenericTensorDescend.ext_packed k R M (stage k T (t+1)) (p+1)
  intro w x
  change GenericRaw.prepend k (M:=M) (N:=T) p t (a.comp (atStage k (M:=M) (N:=N) p f))
      (GenericRaw.pack k M (p+1) w x) =
    GenericRaw.prepend k (M:=N) (N:=T) p t a
      (atStage k (M:=M) (N:=N) (p+1) f (GenericRaw.pack k M (p+1) w x))
  rw [CofaceNaturality.atStage_pack]
  rw [GenericRaw.pack_succ, GenericRaw.pack_succ, GenericRaw.prepend_pure, GenericRaw.prepend_pure]
  simp only [LinearMap.comp_apply, CofaceNaturality.atStage_pack]

theorem rawPre_transition31 (g : RawFamily0 A B) (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    rawPreStage31 k (A:=A) (B:=B) (C:=C) g q (t+1) (transitionStage k (A:=B) (B:=C) q t a) =
      transitionStage k (A:=A) (B:=C) q t (rawPreStage31 k (A:=A) (B:=B) (C:=C) g q t a) := by
  funext p i
  cases p with
  | zero => simp only [rawPreStage31, transitionStage, LinearMap.zero_comp]
  | succ p =>
    simp only [rawPreStage31, transitionStage, prepend_pre_family31, LinearMap.smul_comp, LinearMap.comp_assoc]

theorem internalSign_factor31 (q : ℤ) (p : ℕ) :
    internalSign k q p = exteriorSign k q * eps k p := by
  induction p with
  | zero => simp only [eps_zero,mul_one,internalSign_exact,Nat.cast_zero,add_zero,exteriorSign]
  | succ p ih =>
    have h : internalSign k q (p+1) = internalSign k (q+1) p := by
      rw [internalSign_exact,internalSign_exact]
      have hh : q + ((p+1 : ℕ) : ℤ) = (q+1) + (p : ℤ) := by omega
      rw [hh]
    rw [h,sign_succ,ih,eps_succ,mul_neg]

private theorem sourceD_defect31 (g : RawFamily0 A B) (h : Chain A.cochain (shiftOne31 B).cochain)
    (hh : DefectPreEq31 g h) (p : ℕ) (i : ℤ) (x : stage k (A.term i) p) :
    sourceD k B p i (atStage k (M:=A.term i) (N:=B.term i) p (g i) x) -
      atStage k (M:=A.term (i+1)) (N:=B.term (i+1)) p (g (i+1)) (sourceD k A p i x) =
      atStage k (M:=A.term i) (N:=B.term (i+1)) p (h.app i) x := by
  have he : (B.cochain.d i).comp (g i) - (g (i+1)).comp (A.cochain.d i) = h.app i :=
    LinearMap.ext (hh i)
  have hs := congrArg (atStage k (M:=A.term i) (N:=B.term (i+1)) p) he
  have hin := atStage_comp k (M:=A.term i) (N:=B.term i) (T:=B.term (i+1))
    p (g i) (B.cochain.d i)
  have hout := atStage_comp k (M:=A.term i) (N:=A.term (i+1)) (T:=B.term (i+1))
    p (A.cochain.d i) (g (i+1))
  rw [map_sub,hin,hout] at hs
  exact LinearMap.congr_fun hs x

theorem rawPre_internal_defect31 (g : RawFamily0 A B) (h : Chain A.cochain (shiftOne31 B).cochain)
    (hh : DefectPreEq31 g h) (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    internalStage k (A:=A) (B:=C) q t (rawPreStage31 k (A:=A) (B:=B) (C:=C) g q t a) -
        rawPreStage31 k (A:=A) (B:=B) (C:=C) g (q+1) t (internalStage k (A:=B) (B:=C) q t a) =
      exteriorSign k q • pre k (A:=A) (B:=shiftOne31 B) (C:=C) h (q+1) t (shiftSourceLinear31 k B C q t a) := by
  funext p i
  apply LinearMap.ext
  intro x
  let b := (preCast k C q p t i).comp (a p (i+1))
  let U := sourceD k B p i (atStage k (M:=A.term i) (N:=B.term i) p (g i) x)
  let V := atStage k (M:=A.term (i+1)) (N:=B.term (i+1)) p (g (i+1)) (sourceD k A p i x)
  let z := postD k C q p t i (a p i (atStage k (M:=A.term i) (N:=B.term i) p (g i) x))
  change (z - internalSign k q p • b V) - (z - internalSign k q p • b U) = _
  calc
    _ = internalSign k q p • (b U - b V) := by rw [smul_sub]; abel
    _ = internalSign k q p • b (atStage k (M:=A.term i) (N:=B.term (i+1)) p (h.app i) x) := by
      rw [← map_sub]
      exact congrArg (fun z => internalSign k q p • b z) (sourceD_defect31 k g h hh p i x)
    _ = _ := by
      simp only [Pi.smul_apply,LinearMap.smul_apply,preOrdinaryPlusOne_row31,LinearMap.comp_apply]
      rw [internalSign_factor31, mul_smul]
      rfl

theorem rawPre_total_defect31 (g : RawFamily0 A B) (h : Chain A.cochain (shiftOne31 B).cochain)
    (hh : DefectPreEq31 g h) (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    stageDifferential k (A:=A) (B:=C) q t (rawPreLinear31 k (A:=A) (B:=B) (C:=C) g q t a) -
        rawPreLinear31 k (A:=A) (B:=B) (C:=C) g (q+1) t (stageDifferential k (A:=B) (B:=C) q t a) =
      exteriorSign k q • pre k (A:=A) (B:=shiftOne31 B) (C:=C) h (q+1) t (shiftSourceLinear31 k B C q t a) := by
  change
    (internalStage k (A:=A) (B:=C) q t (rawPreStage31 k (A:=A) (B:=B) (C:=C) g q t a) +
       exteriorStage k (A:=A) (B:=C) q t (rawPreStage31 k (A:=A) (B:=B) (C:=C) g q t a)) -
      rawPreLinear31 k (A:=A) (B:=B) (C:=C) g (q+1) t
        (internalStage k (A:=B) (B:=C) q t a + exteriorStage k (A:=B) (B:=C) q t a) = _
  rw [rawPre_exterior31,map_add]
  calc
    _ = internalStage k (A:=A) (B:=C) q t (rawPreStage31 k (A:=A) (B:=B) (C:=C) g q t a) -
        rawPreStage31 k (A:=A) (B:=B) (C:=C) g (q+1) t (internalStage k (A:=B) (B:=C) q t a) := by
      let u := internalStage k (A:=A) (B:=C) q t (rawPreStage31 k (A:=A) (B:=B) (C:=C) g q t a)
      let v := rawPreStage31 k (A:=A) (B:=B) (C:=C) g (q+1) t (exteriorStage k (A:=B) (B:=C) q t a)
      let w := rawPreStage31 k (A:=A) (B:=B) (C:=C) g (q+1) t (internalStage k (A:=B) (B:=C) q t a)
      change (u + v) - (w + v) = u - w
      abel
    _ = _ := rawPre_internal_defect31 k g h hh q t a

#print axioms rawPre_exterior31
#print axioms rawPre_transition31
#print axioms internalSign_factor31
#print axioms rawPre_total_defect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaRawPreFamily31
end
