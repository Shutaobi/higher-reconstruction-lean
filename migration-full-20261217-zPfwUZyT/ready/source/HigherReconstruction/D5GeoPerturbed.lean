import HigherReconstruction.D5GeoClosedHigher

/-!
# The commutator operator in perturbed arrows

No moment identity on the new arrows is assumed. Each arrow carries only
its two endpoints. The original vertices continue to define the diagonal
projection and the reverse-corner coefficient maps.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

variable {a : Weyl.Vec (Base K)}

abbrev stdD (a : Weyl.Vec (Base K)) := diagram (ideal K) a

def Forward (a : Weyl.Vec (Base K)) (U : Edge → Space a) : Prop :=
  ∀ j, vertex a (src j)*U j=U j ∧ U j*vertex a (src (rev j))=U j

def Tangent (a : Weyl.Vec (Base K)) (U : Edge → Space a) : Prop :=
  Forward a U ∧ Deep a 2 (U-standard a)

theorem forward_proj {U : Edge → Space a} (h : Forward a U) (j : Edge) (x : Space a) :
    (stdD a).proj (bracket (U j) x) =
      bracket (U j) ((stdD a).coeffBlock j x) := by
  have l : (stdD a).E (src j) * U j = U j := (h j).1
  have r : U j * (stdD a).E (src (rev j)) = U j := (h j).2
  rw [bracket,map_sub,Diagram.proj_at _ (src j) _ (by rw [← mul_assoc,l]),
    Diagram.at_proj _ (src (rev j)) _ (by rw [mul_assoc,r])]
  change _ = U j * ((stdD a).E (src (rev j)) * x * (stdD a).E (src j)) -
    (stdD a).E (src (rev j)) * x * (stdD a).E (src j) * U j
  rw [← mul_assoc (U j),← mul_assoc (U j),r,
    mul_assoc _ ((stdD a).E (src j)),l,mul_assoc ((stdD a).E _)]

def projectTuple (a : Weyl.Vec (Base K)) (x : Edge → P K) (j : Edge) :=
  (stdD a).coeffBlock j (π (ideal K) a (x j))

theorem backTuple (x : Edge → P K) : Back a (projectTuple a x) :=
  fun j => ⟨Diagram.block_left (stdD a) j (π (ideal K) a (x j)),
    Diagram.block_right (stdD a) j (π (ideal K) a (x j))⟩

theorem deepTuple {x : Edge → P K} {n : ℕ} (hx : ∀ j, x j ∈ F K n) :
    Deep a n (projectTuple a x) := fun j =>
  coeff_cut _ _ j ((mem_cut _ _ _ _).mpr ⟨_,hx j,rfl⟩)

def viaFlux (U : Edge → Space a) : (Edge → P K) →ₗ[Base K] Space a where
  toFun p := flux U (projectTuple a p)
  map_add' p q := by
    rw [← flux_add]
    congr 1
    funext j
    simp [projectTuple]
  map_smul' r p := by
    simp only [flux,projectTuple,Pi.smul_apply,map_smul,bracket,mul_smul_comm,smul_mul_assoc,
      RingHom.id_apply,smul_sub,Finset.smul_sum]

theorem via_filtered (U : Edge → Space a) (n : ℕ) (x : Edge → P K) (hx : ∀ j, x j ∈ F K n) :
    viaFlux U x ∈ depth a n := by
  have h : Deep a 0 U := fun _ => in_cut_zero _
  simpa only [zero_add] using deep_flux h (deepTuple hx)

def approx (U : Edge → Space a) (k n : ℕ) :=
  (tuple Edge K k).map (viaFlux U) ⊔ depth a n

theorem one_term {U : Edge → Space a} (h : Forward a U) (k n : ℕ) (j : Edge)
    {x : Space a} (hx : x ∈ depth a k) :
    (stdD a).proj (bracket (U j) x) ∈ approx U k n := by
  apply (le_sup_left : (tuple Edge K k).map (viaFlux U) ≤ approx U k n)
  obtain ⟨w,hw,rfl⟩ := (mem_cut _ _ _ _).mp hx
  refine ⟨fun i => if i=j then w else 0,?_,?_⟩
  · intro i _
    change (if i=j then w else 0) ∈ F K k
    split
    · exact hw
    · exact Submodule.zero_mem _
  · rw [forward_proj h]
    simp only [viaFlux,LinearMap.coe_mk,AddHom.coe_mk,flux,projectTuple]
    rw [Finset.sum_eq_single j,if_pos rfl]
    · intro i _ he; simp [he,bracket]
    · simp

theorem exact_via {U : Edge → Space a} {k : ℕ} (y : Space a)
    (hy : ∀ n, y ∈ approx U k n) :
    ∃ p, Back a p ∧ Deep a k p ∧ flux U p = y := by
  have hh (n : ℕ) : ∃ x ∈ tuple Edge K k, viaFlux U x - y ∈ depth a n := by
    obtain ⟨_,⟨x,hx,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp (hy n)
    exact ⟨x,hx,by simpa using (depth a n).neg_mem hz⟩
  obtain ⟨x,hx,h⟩ := bounded_map (viaFlux U) (via_filtered U) k y hh
  exact ⟨_,backTuple x,deepTuple (fun j => hx j trivial),h⟩


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
