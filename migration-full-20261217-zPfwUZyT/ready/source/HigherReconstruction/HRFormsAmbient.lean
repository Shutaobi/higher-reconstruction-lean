import HigherReconstruction.HRFormsProfileMap
import HigherReconstruction.HRFormsRaw

/-! Ambient finite-cut Taylor rows on total-degree-labelled families.
The exterior profile of every slot still fixes the exact crossing sign,
without imposing a homogeneous subtype on an intermediate curvature.
This is the same window, not an assumption on a prolongation. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

abbrev IV (k I : Type) [Field k] [DecidableEq I] (W m n : ℕ) (p : ℤ) :=
  towerIn k I W p m ⊗[k] Forms k n

abbrev OV (P : Palette k I) (W m n : ℕ) (p : ℤ) :=
  towerOut P W p m ⊗[k] Forms k n

abbrev AllIn (k I : Type) [Field k] [DecidableEq I] (W m n : ℕ) (t : ℤ) :=
  ∀ a : ℕ, IV k I W m n (t-a)

def moveOutput (P : Palette k I) (W m n : ℕ) {p q : ℤ} (h : p=q) :
    OV P W m n p →ₗ[k] OV P W m n q := by
  subst q; exact LinearMap.id

theorem move_at {p q : ℤ} (h : p=q) (x : OutDegree P W p n) (m : ℕ) :
    moveOutput P W m n h (x.val m) = (alignOut P W n h x).val m := by
  subst q; rfl

variable (T : Series P W) (t : Fin r → ℤ) (h : 0<r)

def cutProfile (m n : ℕ) (u : Profiles r f) :
    MultilinearMap k (fun i => AllIn k I W m n (t i)) (OV P W m n ((∑ i, t i)-f)) :=
  (moveOutput P W m n (profile_sum t u)).compMultilinearMap
    ((rawSigned (k:=k) (V:=Slots k I W (t-extDegrees u) m) (B:=towerOut P W (∑ i,(t-extDegrees u) i) m) (t-extDegrees u) (extDegrees u) (win T (t-extDegrees u) h m) n).compLinearMap
      (fun i => LinearMap.proj (R:=k) (φ:=fun a : ℕ => IV k I W m n (t i-a)) (u.val i).val))

def cutRow (m n f : ℕ) :
    MultilinearMap k (fun i => AllIn k I W m n (t i)) (OV P W m n ((∑ i, t i)-f)) :=
  ∑ u : Profiles r f, cutProfile T t h m n u

theorem raw_high (p e : Fin r → ℤ) (hm : m<r) (n : ℕ) :
    rawSigned (k:=k) (V:=Slots k I W p m) (B:=towerOut P W (∑ i,p i) m) p e (win T p h m) n = 0 := by
  apply extSlots (V:=Slots k I W p m) (U:=fun _ => Forms k n)
  intro v a
  have hz : win T p h m v = 0 := coded_high T p h m hm v
  rw [rawSigned_pure,hz,HRForms.atom,TensorProduct.zero_tmul,smul_zero]
  rfl

theorem cutRow_high (hm : m<r) (n f : ℕ) (x : ∀ i, AllIn k I W m n (t i)) :
    cutRow T t h m n f x = 0 := by
  rw [cutRow,MultilinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro u _
  rw [cutProfile,LinearMap.compMultilinearMap_apply,MultilinearMap.compLinearMap_apply,
    raw_high T h _ _ hm n,MultilinearMap.zero_apply,map_zero]

#print axioms move_at
#print axioms raw_high
#print axioms cutRow_high
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
