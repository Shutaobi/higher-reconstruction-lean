import HigherReconstruction.HHBarCharDivision

/-!
Eliminate one omitted axis in an arbitrary morphism complex.
The same statement covers a cycle, and a primitive of a reduced
boundary.  In the second case the primitive is replaced, with
unchanged differential, by a primitive over the smaller algebra.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Strip
variable {M : Type*} [AddCommGroup M]

structure Axis (M : Type*) [AddCommGroup M] extends Division M where
  c : M →+ M
  a : M →+ M
  d : M →+ M
  cc : ∀ z, c (c z) = 0
  ca : ∀ z, c (a z) = z - a (c z)
  dd : ∀ z, d (d z) = 0
  dc : ∀ z, d (c z) = -c (d z)
  da : ∀ z, d (a z) = toDivision.Y z - a (d z)
  stable : ∀ z, σ z = z → c z = 0 → σ (d z) = d z
  cx : ∀ z, c (x z) = x (c z)
  cσ : ∀ z, c (σ z) = σ (c z)

namespace Axis
variable (B : Axis M)

theorem cY (v : M) : B.c (B.Y v) = B.Y (B.c v) := by
  have eq : ∀ w, B.Y w = B.d (B.a w) + B.a (B.d w) :=
    fun w => by rw [B.da,sub_add_cancel]
  rw [eq v,map_add,← neg_eq_iff_eq_neg.mpr (B.dc _),B.ca,B.ca,map_sub,eq (B.c v),B.dc v,map_neg]
  abel

theorem cN (v : M) : B.c (B.N v) = B.N (B.c v) := by
  have h := B.cY v
  rw [Division.apply_Y,map_add,B.cx,Division.apply_Y] at h
  exact add_left_cancel h

variable (G H : AddSubgroup M)
    (hn : ∀ v ∈ G, B.N v ∈ G)
    (hs : ∀ v ∈ G, B.σ v ∈ G ∧ B.σ (B.σ v) = B.σ v)
    (hd : ∀ v ∈ G, ∃ u ∈ G, B.x u = v - B.σ v)
    (ha : ∀ v ∈ G, B.a v ∈ H)
    (hac : ∀ v ∈ G, B.a (B.c v) ∈ G)

include hn hs hd in
theorem kernelDivision (v : M) (hv : v ∈ G) (hc : B.c v = 0) :
    ∃ r ∈ G, B.c r = 0 ∧ B.σ r = r ∧ ∃ w ∈ G, v = r + B.Y w := by
  let A := G ⊓ B.c.ker
  have hn' : ∀ z ∈ A, B.N z ∈ A := by
    intro z hz
    exact ⟨hn z hz.1,show B.c (B.N z) = 0 by
      rw [B.cN,show B.c z = 0 from hz.2,map_zero]⟩
  have hs' : ∀ z ∈ A, B.σ z ∈ A ∧ B.σ (B.σ z) = B.σ z := by
    intro z hz
    obtain ⟨h,e⟩ := hs z hz.1
    exact ⟨⟨h,show B.c (B.σ z) = 0 by rw [B.cσ,show B.c z = 0 from hz.2,map_zero]⟩,e⟩
  have hd' : ∀ z ∈ A, ∃ u ∈ A, B.x u = z - B.σ z := by
    intro z hz
    obtain ⟨u,hu,e⟩ := hd z hz.1
    refine ⟨u,⟨hu,B.reg _ ?_⟩,e⟩
    rw [← B.cx,e,map_sub,B.cσ,show B.c z = 0 from hz.2,map_zero,sub_self]
  obtain ⟨r,hr,f,w,hw,g⟩ := B.divide A hn' hs' hd' v ⟨hv,hc⟩
  exact ⟨r,hr.1,hr.2,f,w,hw.1,g⟩

include hn hs hd ha hac in
theorem strip (z : M) (hz : z ∈ G) (hc : B.c (B.d z) = 0) (hf : B.σ (B.d z) = B.d z) :
    ∃ v ∈ H, ∃ r ∈ G, B.c r = 0 ∧ B.σ r = r ∧ z - B.d v = r := by
  obtain ⟨r,hr,cr,sr,w,hw,e⟩ :=
    B.kernelDivision G hn hs hd (z - B.a (B.c z)) (G.sub_mem hz (hac z hz))
      (by rw [map_sub,B.ca,B.cc,map_zero,sub_zero,sub_self])
  have eq : z - B.d (B.a w) = r + B.a (B.c z + B.d w) := by
    rw [B.da,map_add,← sub_eq_of_eq_add' e]
    abel
  have h := congrArg B.d eq
  rw [map_sub,B.dd,sub_zero,map_add,B.da,map_add B.d,B.dc,hc,neg_zero,B.dd,add_zero,
    map_zero,sub_zero] at h
  have he : B.c z + B.d w = 0 := by
    apply B.separate
    rw [← sub_eq_of_eq_add' h,map_sub,hf,B.stable _ sr cr]
  rw [he,map_zero,add_zero] at eq
  exact ⟨B.a w,ha _ hw,r,hr,cr,sr,eq⟩

#print axioms strip
end Axis
end HigherReconstruction.Characteristic.K.Strip
