import HigherReconstruction.D5GeoGradient
import HigherReconstruction.D5GeoMcKayWeights
import HigherReconstruction.GTSurface

/-!
The explicit D5 quotient map into the completed binary-dihedral cover,
fixed by the two generator substitutions, and the two spinor weights and
X-action columns. This does not claim that the quotient map exhausts the
fixed ring, nor identify either label with any chosen native surface module.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.CovariantChart

open Chart (Axis Ring3)
open MvPowerSeries (X C HasSubst hasSubst_of_constantCoeff_zero substAlgHom substAlgHom_X)
universe u
variable {K : Type u} [Field K]

abbrev CoverSeries (K : Type u) := MvPowerSeries Bool K

def coverU : CoverSeries K := X false
def coverV : CoverSeries K := X true
def w : CoverSeries K := (coverU : CoverSeries K) * coverV
def cubeU : CoverSeries K := (coverU : CoverSeries K)^3
def cubeV : CoverSeries K := (coverV : CoverSeries K)^3
def hSum : CoverSeries K := (cubeU : CoverSeries K)^2 + cubeV^2
def hDiff : CoverSeries K := (cubeU : CoverSeries K)^2 - cubeV^2
def half : CoverSeries K := C ((2 : K)⁻¹)

def coverX : CoverSeries K := (half : CoverSeries K) * w * hDiff
def coverY : CoverSeries K := (w : CoverSeries K)^2
def coverZ (ι : K) : CoverSeries K := half * C ι * hSum

def coordinates (ι : K) : Axis → CoverSeries K
  | .x => coverX
  | .u => coverY
  | .z => coverZ ι

theorem coords_subst (ι : K) : HasSubst (coordinates ι) := by
  apply hasSubst_of_constantCoeff_zero
  rintro (_|_|_) <;>
    simp [coordinates,coverX,coverY,coverZ,w,hSum,hDiff,cubeU,cubeV,coverU,coverV,half]

def ambient (ι : K) : Ring3 K →ₐ[K] CoverSeries K := substAlgHom (coords_subst ι)
theorem ambient_axis (ι : K) (j : Axis) : ambient ι (X j) = coordinates ι j :=
  substAlgHom_X (coords_subst ι) j

def rotationArgs (α β : K) : Bool → CoverSeries K
  | false => C α * coverU
  | true => C β * coverV

def reflectionArgs : Bool → CoverSeries K
  | false => -coverV
  | true => coverU

theorem rotation_subst (α β : K) : HasSubst (rotationArgs α β) := by
  apply hasSubst_of_constantCoeff_zero
  rintro (_|_) <;> simp [rotationArgs,coverU,coverV]

theorem reflection_subst : HasSubst (reflectionArgs (K:=K)) := by
  apply hasSubst_of_constantCoeff_zero
  rintro (_|_) <;> simp [reflectionArgs,coverU,coverV]

def rotation (α β : K) : CoverSeries K →ₐ[K] CoverSeries K :=
  substAlgHom (rotation_subst α β)

def reflection : CoverSeries K →ₐ[K] CoverSeries K :=
  substAlgHom reflection_subst

@[simp] theorem rot_u (α β : K) : rotation α β coverU = C α * coverU :=
  substAlgHom_X (rotation_subst α β) false
@[simp] theorem rot_v (α β : K) : rotation α β coverV = C β * coverV :=
  substAlgHom_X (rotation_subst α β) true
@[simp] theorem ref_u : reflection (coverU : CoverSeries K) = -coverV :=
  substAlgHom_X reflection_subst false
@[simp] theorem ref_v : reflection (coverV : CoverSeries K) = coverU :=
  substAlgHom_X reflection_subst true

@[simp] theorem rot_c (α β z : K) : rotation α β (C z) = C z :=
  (rotation α β).commutes z
@[simp] theorem ref_c (z : K) : reflection (C z) = C z :=
  (reflection (K:=K)).commutes z

theorem rot_w (α β : K) (ab : α*β=1) : rotation α β w = w := by
  change rotation α β ((coverU : CoverSeries K)*coverV) = _
  rw [map_mul,rot_u,rot_v]
  calc
    (C α*coverU)*(C β*coverV) = (C α*C β)*w := by unfold w; ring
    _ = w := by rw [←map_mul,ab,map_one,one_mul]

theorem rot_cubeU (α β : K) (hα : α^3 = -1) : rotation α β cubeU = -cubeU := by
  unfold cubeU
  rw [map_pow,rot_u,mul_pow,←map_pow,hα,map_neg,map_one,neg_one_mul]

theorem rot_cubeV (α β : K) (hβ : β^3 = -1) : rotation α β cubeV = -cubeV := by
  unfold cubeV
  rw [map_pow,rot_v,mul_pow,←map_pow,hβ,map_neg,map_one,neg_one_mul]

theorem ref_w : reflection (w : CoverSeries K) = -w := by
  simp only [w,map_mul,ref_u,ref_v]
  ring

theorem ref_cubeU : reflection (cubeU : CoverSeries K) = -cubeV := by
  simp only [cubeU,cubeV,map_pow,ref_u]
  ring

theorem ref_cubeV : reflection (cubeV : CoverSeries K) = cubeU := by
  simp only [cubeU,cubeV,map_pow,ref_v]

theorem rot_coords (ι α β : K) (ab : α*β=1) (hα : α^3 = -1) (hβ : β^3 = -1)
    (j : Axis) : rotation α β (coordinates ι j) = coordinates ι j := by
  cases j <;>
    simp only [coordinates,coverX,coverY,coverZ,half,hSum,hDiff,
      map_mul,map_pow,map_add,map_sub,rot_c,rot_w α β ab,rot_cubeU α β hα,rot_cubeV α β hβ] <;>
    ring

theorem ref_coords (ι : K) (j : Axis) : reflection (coordinates ι j) = coordinates ι j := by
  cases j <;>
    simp only [coordinates,coverX,coverY,coverZ,half,hSum,hDiff,
      map_mul,map_pow,map_add,map_sub,ref_c,ref_w,ref_cubeU,ref_cubeV] <;> ring

/-- Fixed by the actual two formal-series generator substitutions. -/
def fixedPair (α β : K) : Subalgebra K (CoverSeries K) where
  carrier := {f | rotation α β f = f ∧ reflection f = f}
  zero_mem' := ⟨map_zero _, map_zero _⟩
  one_mem' := ⟨map_one _, map_one _⟩
  add_mem' := fun hx hy => ⟨by rw [map_add,hx.1,hy.1], by rw [map_add,hx.2,hy.2]⟩
  mul_mem' := fun hx hy => ⟨by rw [map_mul,hx.1,hy.1], by rw [map_mul,hx.2,hy.2]⟩
  algebraMap_mem' := fun a => ⟨(rotation α β).commutes a,(reflection (K:=K)).commutes a⟩

private theorem cover_sq (ι : K) (hi : ι^2 = -1) : (C ι : CoverSeries K)^2 = -1 := by
  rw [←map_pow,hi,map_neg,map_one]

private theorem cube_mul : (cubeU : CoverSeries K)*cubeV = w^3 := by
  exact (mul_pow coverU coverV 3).symm

section Tame
variable [CharZero K]

private theorem two_half : (2 : CoverSeries K)*half = 1 := by
  unfold half
  have hc : (2 : CoverSeries K) = C (2:K) := (map_ofNat _ _).symm
  rw [hc,←map_mul,mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0),map_one]

theorem surface_relation (ι : K) (hi : ι^2 = -1) :
    (coverX : CoverSeries K)^2 + coverY * (coverZ ι)^2 + coverY^4 = 0 := by
  calc
    (coverX : CoverSeries K)^2 + coverY * (coverZ ι)^2 + coverY^4 =
        ((w : CoverSeries K)^2 * half^2 * (hDiff^2 + (C ι : CoverSeries K)^2 * hSum^2) + w^8) := by
      unfold coverX coverY coverZ
      ring
    _ = -(((2 : CoverSeries K)*half)^2) * ((w : CoverSeries K)^2 * (cubeU*cubeV)^2) + w^8 := by
      rw [cover_sq ι hi]
      unfold hSum hDiff
      ring
    _ = 0 := by rw [two_half,cube_mul]; ring

theorem ambient_surf (ι : K) (hi : ι^2 = -1) : ambient ι Surface.surf = 0 := by
  simpa only [Surface.surf,map_add,map_mul,map_pow,ambient_axis,coordinates] using
    surface_relation ι hi

/-- This is literally the scalar ring of the native zero-frame, not merely
another analytically isomorphic D5 equation. -/
def onCentral (ι : K) (hi : ι^2 = -1) : Fibre.RingOf (Surface.surf : Ring3 K) →ₐ[K] CoverSeries K :=
  Ideal.Quotient.liftₐ _ (ambient ι) (fun f hf => by
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul,ambient_surf ι hi,zero_mul])

theorem onCentral_fixed (ι : K) (hi : ι^2 = -1) (α β : K)
    (ab : α*β=1) (hα : α^3 = -1) (hβ : β^3 = -1)
    (f : Fibre.RingOf (Surface.surf : Ring3 K)) :
    rotation α β (onCentral ι hi f) = onCentral ι hi f ∧
    reflection (onCentral ι hi f) = onCentral ι hi f := by
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective f
  change rotation α β (ambient ι g) = ambient ι g ∧
    reflection (ambient ι g) = ambient ι g
  exact ⟨Chart.composed (coords_subst ι) (rotation_subst α β) (coords_subst ι)
      (rot_coords ι α β ab hα hβ) g,
    Chart.composed (coords_subst ι) reflection_subst (coords_subst ι) (ref_coords ι) g⟩

/-- Factor the actual D5 quotient map into the fixed pair. Bijectivity
is the separate completed invariant presentation. -/
def onFixed (ι : K) (hi : ι^2 = -1) (α β : K) (ab : α*β=1)
    (hα : α^3 = -1) (hβ : β^3 = -1) : Fibre.RingOf (Surface.surf : Ring3 K) →ₐ[K] fixedPair α β :=
  (onCentral ι hi).codRestrict (fixedPair α β) (onCentral_fixed ι hi α β ab hα hβ)

end Tame

def spinF (ell : K) : CoverSeries K := cubeU + C ell*cubeV
def spinG (ell : K) : CoverSeries K := w * (cubeU - C ell*cubeV)

theorem spin_rot (ell α β : K) (ab : α*β=1) (hα : α^3 = -1) (hβ : β^3 = -1) :
    rotation α β (spinF ell) = -spinF ell ∧ rotation α β (spinG ell) = -spinG ell := by
  constructor <;> simp only [spinF,spinG,map_add,map_sub,map_mul,rot_c,rot_w α β ab,
    rot_cubeU α β hα,rot_cubeV α β hβ] <;> ring

theorem spin_ref (ell : K) (hE : ell^2 = -1) :
    reflection (spinF ell) = C ell * spinF ell ∧ reflection (spinG ell) = C ell * spinG ell := by
  have hh := cover_sq ell hE
  constructor
  · simp only [spinF,map_add,map_mul,ref_c,ref_cubeU,ref_cubeV]
    linear_combination -(cubeV : CoverSeries K)*hh
  · simp only [spinG,map_sub,map_mul,ref_c,ref_w,ref_cubeU,ref_cubeV]
    linear_combination (w*cubeV : CoverSeries K)*hh

def spinLeaf : Bool → McKayWeights.Leaf
  | false => .minus
  | true => .plus

def spinEigen (ι : K) : Bool → K
  | false => ι
  | true => -ι

/-- The displayed choice of semi-invariant eigenvalue is inverse to the
representation character in the diagonal Auslander invariant. -/
theorem marked_reflection (ι : K) (hi : ι^2 = -1) (p : Bool) :
    C ((spinLeaf p).s ι) * reflection (spinF (spinEigen ι p)) = spinF (spinEigen ι p) ∧
    C ((spinLeaf p).s ι) * reflection (spinG (spinEigen ι p)) = spinG (spinEigen ι p) := by
  have hc : (spinEigen ι p)^2 = -1 := by
    cases p
    · exact hi
    · change (-ι)^2 = -1
      rw [neg_sq,hi]
  have inv : (spinLeaf p).s ι * spinEigen ι p = 1 := by
    cases p
    · change (-ι)*ι = 1
      rw [neg_mul,←sq,hi,neg_neg]
    · change ι*(-ι) = 1
      rw [mul_neg,←sq,hi,neg_neg]
  obtain ⟨hF,hG⟩ := spin_ref _ hc
  constructor
  · rw [hF,←mul_assoc,←map_mul,inv,map_one,one_mul]
  · rw [hG,←mul_assoc,←map_mul,inv,map_one,one_mul]

/-- The actual two-equalizer model for a diagonal rank-one covariant.
The ring action below uses the literal centralRing quotient map. -/
def spinorCovariant (ι α β : K) (p : Bool) : Set (CoverSeries K) :=
  {g | C ((spinLeaf p).r ι) * rotation α β g = g ∧
    C ((spinLeaf p).s ι) * reflection g = g}

theorem spinor_generators (ι α β : K) (hi : ι^2 = -1)
    (ab : α*β=1) (hα : α^3 = -1) (hβ : β^3 = -1) (p : Bool) :
    spinF (spinEigen ι p) ∈ spinorCovariant ι α β p ∧
    spinG (spinEigen ι p) ∈ spinorCovariant ι α β p := by
  have hR : (spinLeaf p).r ι = -1 := by
    cases p <;> simp [spinLeaf,McKayWeights.Leaf.r,McKayWeights.Leaf.s,hi]
  obtain ⟨rF,rG⟩ := spin_rot (spinEigen ι p) α β ab hα hβ
  obtain ⟨sF,sG⟩ := marked_reflection ι hi p
  refine ⟨⟨?_,sF⟩,⟨?_,sG⟩⟩
  · change C ((spinLeaf p).r ι) * rotation α β (spinF (spinEigen ι p)) = _
    rw [hR,rF,map_neg,map_one,neg_one_mul,neg_neg]
  · change C ((spinLeaf p).r ι) * rotation α β (spinG (spinEigen ι p)) = _
    rw [hR,rG,map_neg,map_one,neg_one_mul,neg_neg]

section Tame
variable [CharZero K]

theorem spinor_central (ι α β : K) (hi : ι^2 = -1) (ab : α*β=1)
    (hα : α^3 = -1) (hβ : β^3 = -1) (p : Bool)
    (c : Fibre.RingOf (Surface.surf : Ring3 K)) {g : CoverSeries K}
    (hg : g ∈ spinorCovariant ι α β p) : onCentral ι hi c * g ∈ spinorCovariant ι α β p := by
  obtain ⟨hr,hs⟩ := onCentral_fixed ι hi α β ab hα hβ c
  obtain ⟨hR,hS⟩ := hg
  constructor
  · change C ((spinLeaf p).r ι) * rotation α β (onCentral ι hi c * g) = _
    calc
      _ = onCentral ι hi c * (C ((spinLeaf p).r ι) * rotation α β g) := by rw [map_mul,hr]; ring
      _ = _ := by rw [hR]
  · change C ((spinLeaf p).s ι) * reflection (onCentral ι hi c * g) = _
    calc
      _ = onCentral ι hi c * (C ((spinLeaf p).s ι) * reflection g) := by rw [map_mul,hs]; ring
      _ = _ := by rw [hS]

omit [CharZero K] in
private theorem c_mul_z (ι : K) (hi : ι^2 = -1) :
    C ι * coverZ ι = -((half : CoverSeries K) * hSum) := by
  calc
    _ = (C ι)^2 * half * hSum := by unfold coverZ; ring
    _ = _ := by rw [cover_sq ι hi]; ring

/-- The two exact X-action columns on the displayed weight vectors. The
actual completed R-module and its ideal presentation do not follow from
these polynomial equations alone: both also need the completed basis. -/
theorem spin_X (ι ell : K) (hi : ι^2 = -1) (hE : ell^2 = -1) :
    coverX * spinF ell = C ell*coverY^2*spinF ell - (C ι*coverZ ι)*spinG ell ∧
    coverX * spinG ell = -(C ι*coverZ ι)*coverY*spinF ell - C ell*coverY^2*spinG ell := by
  have hw : (cubeU : CoverSeries K)*cubeV = w^3 := cube_mul
  have h2 : (2 : CoverSeries K)*half = 1 := two_half
  have hL := cover_sq ell hE
  constructor
  · rw [c_mul_z ι hi]
    unfold coverX coverY spinF spinG hSum hDiff
    linear_combination (w*cubeU*cubeV*(C ell*cubeU-cubeV))*h2 +
      (w*(C ell*cubeU-cubeV))*hw - (w^4*cubeV)*hL
  · rw [c_mul_z ι hi]
    unfold coverX coverY spinF spinG hSum hDiff
    linear_combination -(w^2*cubeU*cubeV*(C ell*cubeU+cubeV))*h2 -
      (w^2*(C ell*cubeU+cubeV))*hw - (w^5*cubeV)*hL

end Tame

#print axioms onFixed
#print axioms spinor_generators
#print axioms spinor_central
#print axioms spin_X

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.CovariantChart
end
