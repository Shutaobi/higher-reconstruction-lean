import HigherReconstruction.HHBarCharKernel
import HigherReconstruction.HHBarCharAd

/-!
# §2.4: the adjoint operator on the actual Hochschild quotient

Index 0 in the suspended Lie algebra is unsuspended degree 1.
No nilpotence or finite Hochschild dimension is needed here.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}


namespace AlgebraBar
set_option maxHeartbeats 450000

variable (B : AlgebraBar k g)

def chainAd (w : B.cycles 0) (p : ℤ) : B.cycles p →ₗ[k] B.cycles p where
  toFun c := ⟨comm 0 p w.val c.val, by
    have f := B.bracket_mem w c
    rw [zero_add] at f
    exact f⟩
  map_add' x y := by
    apply Subtype.ext
    change comm 0 p w.val (x.val+y.val) = comm 0 p w.val x.val + comm 0 p w.val y.val
    rw [comm,comm,comm,LinearMap.add_comp,LinearMap.comp_add,smul_add]; abel
  map_smul' a x := by
    apply Subtype.ext
    change comm 0 p w.val (a • x.val) = a • comm 0 p w.val x.val
    rw [comm,comm,LinearMap.smul_comp,LinearMap.comp_smul,
      smul_comm (koszulSign k (0*p)) a,smul_sub]

theorem chainAd_exact (w : B.cycles 0) (z : B.cycles p) (h : z ∈ B.boundaries p) :
    B.chainAd w p z ∈ B.boundaries p := by
  obtain ⟨D,f,e⟩ := B.chainBracket_boundary_right w z h
  change B.diff (0+p-1) D = comm 0 p w.val z.val at e
  rw [zero_add] at e f
  exact ⟨D,f,e⟩

def ad (w : B.cycles 0) (p : ℤ) : B.HH p →ₗ[k] B.HH p where
  toFun := Quotient.lift (fun x => B.cls p (B.chainAd w p x)) (by
    intro x y h
    apply (B.cls_eq _ _).mpr
    rw [show B.chainAd w p x - B.chainAd w p y = B.chainAd w p (x-y) from
      Subtype.ext (comm_sub_right 0 p w.val x.val y.val).symm]
    exact B.chainAd_exact w _ ((B.cls_eq x y).mp (Quotient.sound h)))
  map_add' x y := by
    obtain ⟨u,rfl⟩ := B.cls_surjective p x
    obtain ⟨v,rfl⟩ := B.cls_surjective p y
    rw [← map_add]
    change B.cls p (B.chainAd w p (u+v)) = B.cls p (B.chainAd w p u) + B.cls p (B.chainAd w p v)
    rw [map_add,map_add]
  map_smul' c x := by
    obtain ⟨u,rfl⟩ := B.cls_surjective p x
    rw [← map_smul]
    change B.cls p (B.chainAd w p (c • u)) = c • B.cls p (B.chainAd w p u)
    rw [map_smul,map_smul]

theorem ad_mk (w : B.cycles 0) (x : B.cycles p) :
    B.ad w p (B.cls p x) = B.cls p (B.chainAd w p x) := rfl

def transport {i j : ℤ} (e : i = j) : B.HH i →ₗ[k] B.HH j := e ▸ LinearMap.id

theorem transport_cls {i j : ℤ} (e : i = j) (x : B.cycles i) (y : B.cycles j)
    (h : x.val = y.val) : B.transport e (B.cls i x) = B.cls j y := by
  subst j
  have : x = y := Subtype.ext h
  rw [this]; rfl

theorem ad_eq (w : B.cycles 0) (x : B.HH p) :
    B.ad w p x = B.transport (zero_add p) (B.bracket 0 p (B.cls 0 w) x) := by
  obtain ⟨z,rfl⟩ := B.cls_surjective p x
  rw [ad_mk,bracket_mk]
  exact (B.transport_cls (zero_add p) (B.chainBracket 0 p w z) (B.chainAd w p z) rfl).symm

theorem ad_independent {w u : B.cycles 0} (e : B.cls 0 w = B.cls 0 u) :
    B.ad w p = B.ad u p := by
  apply LinearMap.ext
  intro x
  rw [ad_eq,ad_eq,e]

theorem ad_iterate (w : B.cycles 0) (z : B.cycles p) (n : ℕ) :
    (⇑(B.ad w p))^[n] (B.cls p z) = B.cls p ((⇑(B.chainAd w p))^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,ad_mk,Function.iterate_succ_apply']

theorem chainAd_iterate {w : B.cycles 0} {x : Letters k A} (hw : w.val = put g 0 x)
    (z : B.cycles p) (n : ℕ) :
    ((⇑(B.chainAd w p))^[n] z).val = adPower g x p z.val n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',adPower]
    change comm 0 p w.val ((⇑(B.chainAd w p))^[n] z).val = _
    rw [hw,ih]

#print axioms ad_eq
#print axioms ad_independent
#print axioms chainAd_iterate
end AlgebraBar
end HigherReconstruction.Characteristic
