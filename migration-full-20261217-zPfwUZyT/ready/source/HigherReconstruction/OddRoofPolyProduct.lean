import HigherReconstruction.OddRoofPolyBlock
/-! Splitting every weight tail as a product of its actual homogeneous
pieces. The exact-weight pieces are taken as submodules of Poly, not
externally prescribed copies. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


variable [DecidableEq I] {W : ℕ} {d c : ℤ}

def part (n : ℕ) (x : space k I W d c) : slice k I W d (c+n) :=
  (coordinates k d (fun j : Key I => wt W j = c + n)).symm (fun j => entry j.val x.val)

theorem part_apply (n : ℕ) (x : space k I W d c) (j : Key I)
    (h : Fits d (fun j : Key I => wt W j = c+n) j) :
    entry j (part n x).val = entry j x.val :=
  congrFun ((coordinates k d (fun j : Key I => wt W j = c+n)).apply_symm_apply
    (fun i => entry i.val x.val)) ⟨j,h⟩

def parts (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d c : ℤ) :
    space k I W d c →ₗ[k] ((n : ℕ) → slice k I W d (c+n)) where
  toFun x n := part n x
  map_add' := by
    intro x y
    funext n
    apply key_ext
    intro j hj
    change entry j (part n (x+y)).val = entry j ((part n x).val + (part n y).val)
    rw [part_apply n _ j hj,map_add,part_apply n x j hj,part_apply n y j hj]
    exact map_add _ _ _
  map_smul' := by
    intro a x
    funext n
    apply key_ext
    intro j hj
    change entry j (part n (a • x)).val = entry j (a • (part n x).val)
    rw [part_apply n _ j hj,map_smul,part_apply n x j hj]
    exact map_smul _ _ _

theorem parts_bijective : Function.Bijective (parts k I W d c) := by
  constructor
  · intro x y h
    apply key_ext
    intro j hj
    let n := (wt W j - c).toNat
    have hc : c ≤ wt W j := hj.2
    have hn : Fits d (fun t : Key I => wt W t = c+n) j :=
      ⟨hj.1,show wt W j = c+n by dsimp [n]; omega⟩
    have eq : part n x = part n y := congrFun h n
    rw [← part_apply n _ j hn,eq,part_apply n y j hn]
  · intro v
    obtain ⟨x,hx⟩ := realize (d:=d) (S:=fun j : Key I => c ≤ wt W j)
      (fun j => entry j (v (wt W j-c).toNat).val)
    refine ⟨x,?_⟩
    funext n
    apply key_ext
    intro j hj
    have hn : wt W j = c+n := hj.2
    have hxj : Fits d (fun i : Key I => c ≤ wt W i) j :=
      ⟨hj.1,show c ≤ wt W j by omega⟩
    change entry j (part n x).val = _
    rw [part_apply n x j hj,hx j hxj,show (wt W j-c).toNat = n by omega]

def product (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d c : ℤ) :
    space k I W d c ≃ₗ[k] ((n : ℕ) → slice k I W d (c+n)) :=
  LinearEquiv.ofBijective _ parts_bijective

theorem product_filtration (x : space k I W d c) (m : ℕ) :
    x.val ∈ space k I W d (c+m) ↔ ∀ n : ℕ, n < m → product k I W d c x n = 0 := by
  constructor
  · intro hx n hn
    apply key_ext
    intro j hj
    have h : wt W j = c+n := hj.2
    change entry j (part n x).val = entry j (0 : Poly k I)
    rw [map_zero,part_apply n x j hj]
    exact high_zero hx (by omega)
  · intro h
    apply (low_iff x.property).2
    intro j hj
    by_contra he
    have hz := fits x j he
    have hc : c ≤ wt W j := hz.2
    let n := (wt W j-c).toNat
    have hn : Fits d (fun t : Key I => wt W t = c+n) j :=
      ⟨hz.1,show wt W j = c+n by dsimp [n]; omega⟩
    have eq : part n x = 0 := h n (by dsimp [n]; omega)
    apply he
    rw [← part_apply n x j hn,eq]
    exact map_zero _

#print axioms part_apply
#print axioms parts_bijective
#print axioms product
#print axioms product_filtration
end HigherReconstruction.OddRoof.DiscChart.Weight
