import HigherReconstruction.D5GeoFunctorial
import HigherReconstruction.D5GeoAxis

/-!
# The lift's coordinate change gives an isomorphism of complete rings

The arc still used in the moment evaluation is ξ(c). In the other
chart, before changing the equation, the surface parameter is L ξ(c).
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

variable {K : Type*} [Field K]


namespace Marking
open MvPowerSeries (X C HasSubst substAlgHom)

local notation "𝕋" => (X V.t : S K)
local notation "𝕐" => (X V.y : S K)
local notation "ℤz" => (X V.z : S K)
local notation "𝕏" => (X V.x : S K)
local instance : Fintype V := Fintype.ofList [V.t,V.y,V.z,V.x] (by intro i; cases i <;> simp)

def coords (a : V → K) (i : V) : S K := C (a i) * X i

theorem valid (a : V → K) : HasSubst (coords a) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  simp [coords]

def dilation (a : V → K) : S K →ₐ[K] S K := substAlgHom (valid a)

theorem dilation_X (a : V → K) (i : V) : dilation a (X i) = C (a i) * X i :=
  MvPowerSeries.substAlgHom_X (valid a) i

theorem revert (a b : V → K) (h : ∀ i, a i * b i = 1) :
    (dilation b).comp (dilation a) = AlgHom.id K (S K) := by
  apply AlgHom.ext
  refine Geometry.Chart.composed_id (valid a) (valid b) ?_
  intro i
  change dilation b (C (a i) * X i) = X i
  rw [map_mul,show dilation b (C (a i)) = C (a i) from AlgHom.commutes _ _,
    dilation_X,← mul_assoc,← map_mul,h,map_one,one_mul]

variable (m : Marking K)

def factor : V → K
  | .t => 1
  | .x => m.s^4
  | .y => m.s^2
  | .z => m.s^3*orbitProduct m.ε

theorem nonzero (i : V) : m.factor i ≠ 0 := by
  cases i
  · exact one_ne_zero
  · exact pow_ne_zero 2 m.nz
  · exact m.unit_z
  · exact pow_ne_zero 4 m.nz

def coordinate : S K ≃ₐ[K] S K :=
  AlgEquiv.ofAlgHom (dilation m.factor) (dilation (fun i => (m.factor i)⁻¹))
    (revert _ _ (fun i => inv_mul_cancel₀ (m.nonzero i)))
    (revert _ _ (fun i => mul_inv_cancel₀ (m.nonzero i)))

theorem fixes_t : m.coordinate 𝕋 = 𝕋 := by
  change dilation m.factor 𝕋 = 𝕋
  rw [dilation_X,factor,map_one,one_mul]

theorem fixes_C : m.coordinate.toRingEquiv.toRingHom.comp C = (C : K →+* S K) := by
  apply RingHom.ext
  intro a
  exact m.coordinate.commutes a

theorem fixed_arc (c : K) :
    m.coordinate.toRingEquiv.toRingHom ∘ surfaceArc c = surfaceArc c := by
  unfold surfaceArc
  rw [map_arc,m.fixes_C,show m.coordinate.toRingEquiv.toRingHom 𝕋 = 𝕋 from m.fixes_t]

theorem fixed_marked (c : K) :
    m.coordinate.toRingEquiv.toRingHom ∘ m.over C (surfaceArc c) = m.over C (surfaceArc c) := by
  rw [map_marked,m.fixes_C,m.fixed_arc]

def raw (c : K) : S K := familyH (m.over C (surfaceArc c)) 𝕏 𝕐 ℤz

variable [CharZero K]

theorem transforms (c : K) : m.coordinate (m.raw c) = C (m.s^8) * H_c c := by
  change m.coordinate.toRingEquiv.toRingHom (familyH (m.over C (surfaceArc c)) 𝕏 𝕐 ℤz) = _
  rw [map_H,m.fixed_marked,← surface_H]
  change familyH _ (dilation m.factor 𝕏) (dilation m.factor 𝕐) (dilation m.factor ℤz) = _
  have hx : dilation m.factor 𝕏 = m.fx C 𝕏 := by rw [dilation_X,factor]; rfl
  have hy : dilation m.factor 𝕐 = m.fy C 𝕐 := by rw [dilation_X,factor]; rfl
  have hz : dilation m.factor ℤz = m.fz C ℤz := by rw [dilation_X,factor]; rfl
  rw [hx,hy,hz,m.identifies]

abbrev hypersurface (f : S K) := S K ⧸ Ideal.span ({f} : Set (S K))

def ringEquiv (c : K) : hypersurface (m.raw c) ≃ₐ[K] hypersurface (H_c c) := by
  refine Ideal.quotientEquivAlg _ _ m.coordinate ?_
  rw [Ideal.map_span,Set.image_singleton]
  change Ideal.span {H_c c} = Ideal.span {m.coordinate (m.raw c)}
  rw [m.transforms,Ideal.span_singleton_mul_left_unit (((isUnit_iff_ne_zero.mpr m.nz).pow 8).map C)]

end Marking

end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
