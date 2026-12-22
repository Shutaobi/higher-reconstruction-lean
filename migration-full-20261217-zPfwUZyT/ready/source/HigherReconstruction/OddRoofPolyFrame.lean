import HigherReconstruction.OddRoofPolyGrade
/-! Coordinates of the actual graded polyvectors. A fixed Lie degree
determines at most one Laurent exponent in each exterior coefficient.
This is what allows arbitrary products of the formal coordinates even
though the underlying Laurent algebra only admits finite supports. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


structure Key (I : Type*) where
  s : Finset (Option I)
  r : ℤ
  e : I →₀ ℕ

def entry (j : Key I) : Poly k I →ₗ[k] k :=
  (MvPowerSeries.coeff j.e).comp (projection j.s j.r)

@[simp] theorem entry_apply (j : Key I) (p : Poly k I) :
    entry j p = coeff j.e ((p j.s) j.r) := rfl

theorem ext {p q : Poly k I} (h : ∀ j : Key I, entry j p = entry j q) : p = q := by
  funext s
  apply Finsupp.ext
  intro r
  apply MvPowerSeries.ext
  exact fun e => h ⟨s,r,e⟩

def Fits (d : ℤ) (S : Key I → Prop) (j : Key I) : Prop := deg j.s j.r = d ∧ S j

def block (k : Type*) [Field k] (d : ℤ) (S : Key I → Prop) : Submodule k (Poly k I) where
  carrier := {p | ∀ j, ¬Fits d S j → entry j p = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hx hy j hj => by rw [map_add,hx j hj,hy j hj,zero_add]
  smul_mem' := fun a _ hx j hj => by rw [map_smul,hx j hj,smul_zero]

def exponent (d : ℤ) (s : Finset (Option I)) : ℤ := (d+1-(s.card:ℤ))/2

theorem exponent_unique {j : Key I} {d : ℤ} (h : deg j.s j.r = d) :
    j.r = exponent d j.s := by
  unfold exponent
  unfold deg at h
  omega

def assemble (d : ℤ) (v : Key I → k) : Poly k I :=
  fun s => mon (exponent d s) (fun e => v ⟨s,exponent d s,e⟩)

theorem assemble_apply {d : ℤ} (v : Key I → k) (support : ∀ j, v j ≠ 0 → deg j.s j.r = d)
    (j : Key I) : entry j (assemble d v) = v j := by
  obtain ⟨s,r,e⟩ := j
  change coeff e ((Finsupp.single (exponent d s)
    (fun a => v ⟨s,exponent d s,a⟩ : MvPowerSeries I k)) r) = v ⟨s,r,e⟩
  by_cases h : r = exponent d s
  · subst r
    rw [Finsupp.single_eq_same]
    rfl
  rw [Finsupp.single_eq_of_ne h,map_zero]
  exact Eq.symm (Classical.byContradiction fun hn => h (exponent_unique (support ⟨s,r,e⟩ hn)))

variable {d : ℤ} {S : Key I → Prop}

theorem fits (x : block k d S) (j : Key I) (h : entry j x.val ≠ 0) : Fits d S j :=
  Classical.byContradiction fun hn => h (x.property _ hn)

def readBlock (k : Type*) [Field k] (d : ℤ) (S : Key I → Prop) :
    block k d S →ₗ[k] ({j : Key I // Fits d S j} → k) where
  toFun x j := entry j.val x.val
  map_add' x y := funext fun j => map_add (entry j.val) x.val y.val
  map_smul' c x := funext fun j => map_smul (entry j.val) c x.val

theorem readBlock_bijective : Function.Bijective (readBlock k d S) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply ext
    intro j
    by_cases hj : Fits d S j
    · exact congrFun h ⟨j,hj⟩
    rw [x.property _ hj,y.property _ hj]
  · intro q
    classical
    let v : Key I → k := fun j => if hj : Fits d S j then q ⟨j,hj⟩ else 0
    have hv : ∀ j, v j ≠ 0 → deg j.s j.r = d := by
      intro j h
      by_cases hj : Fits d S j
      · exact hj.1
      exact (h (dif_neg hj)).elim
    have ha : assemble d v ∈ block k d S := by
      intro j hj
      rw [assemble_apply v hv]
      exact dif_neg hj
    refine ⟨⟨_,ha⟩,funext fun j => ?_⟩
    change entry j.val (assemble d v) = q j
    rw [assemble_apply v hv]
    exact dif_pos j.property

def coordinates (k : Type*) [Field k] (d : ℤ) (S : Key I → Prop) :
    block k d S ≃ₗ[k] ({j : Key I // Fits d S j} → k) :=
  LinearEquiv.ofBijective _ readBlock_bijective

#print axioms ext
#print axioms exponent_unique
#print axioms assemble_apply
#print axioms fits
#print axioms readBlock_bijective
#print axioms coordinates
end HigherReconstruction.OddRoof.DiscChart.Weight
