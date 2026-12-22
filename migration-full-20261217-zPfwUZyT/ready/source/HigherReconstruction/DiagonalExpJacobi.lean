import HigherReconstruction.HHBarCharPolynomial
import HigherReconstruction.DiagonalExpAdd

/-! # Degree-zero Lie derivation, directly on the actual coderivations -/
noncomputable section
namespace HigherReconstruction.Characteristic.AlgebraBar
open BarTriangular BarCoderivation BarDesuspension HHBarMap FlowExp
variable {k A : Type*} [Field k] {g : A → ℤ} (B : AlgebraBar k g)
    {p q : ℤ} {w v : B.cycles 0} {r : ℕ}
set_option maxHeartbeats 700000

theorem jacobi₀ (p q : ℤ) (W X Y : Op k A) :
    comm 0 (p+q) W (comm p q X Y) =
      comm p q (comm 0 p W X) Y + comm p q X (comm 0 q W Y) := by
  simp only [comm,zero_mul,sign_zero,one_smul,LinearMap.comp_sub,LinearMap.sub_comp,
    LinearMap.smul_comp,LinearMap.comp_smul,LinearMap.comp_assoc,smul_sub]
  abel

theorem chain_derived (w : B.cycles 0) (x : B.cycles p) (y : B.cycles q) :
    B.chainAd w (p+q) (B.chainBracket p q x y) =
      B.chainBracket p q (B.chainAd w p x) y + B.chainBracket p q x (B.chainAd w q y) :=
  Subtype.ext (jacobi₀ p q w.val x.val y.val)

theorem ad_bracket (w : B.cycles 0) (x : B.HH p) (y : B.HH q) :
    B.ad w (p+q) (B.bracket p q x y) =
      B.bracket p q (B.ad w p x) y + B.bracket p q x (B.ad w q y) := by
  obtain ⟨x,rfl⟩ := B.cls_surjective p x
  obtain ⟨y,rfl⟩ := B.cls_surjective q y
  rw [bracket_mk,ad_mk,ad_mk,ad_mk,chain_derived,map_add,bracket_mk,bracket_mk]

theorem ad_add (v w : B.cycles 0) (p : ℤ) :
    B.ad (v+w) p = B.ad v p + B.ad w p := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := B.cls_surjective p x
  rw [LinearMap.add_apply,ad_mk,ad_mk,ad_mk,← map_add]
  apply congrArg
  apply Subtype.ext
  change comm 0 p (v.val+w.val) a.val = comm 0 p v.val a.val + comm 0 p w.val a.val
  simp only [comm,LinearMap.add_comp,LinearMap.comp_add,smul_add]
  abel

theorem ad_comm (hv : B.Strict v) (hw : B.Strict w) (p : ℤ) :
    Function.Commute (B.ad v p) (B.ad w p) := by
  intro x
  obtain ⟨x,rfl⟩ := B.cls_surjective p x
  rw [ad_mk,ad_mk,ad_mk,ad_mk]
  apply congrArg
  apply Subtype.ext
  change comm 0 p v.val (comm 0 p w.val x.val) = comm 0 p w.val (comm 0 p v.val x.val)
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb⟩ := hw
  have e : comm 0 0 v.val w.val = 0 := by
    have h1 := (show Form g 0 v.val from v.property.1).empty_grade
    have h2 := (show Form g 0 w.val from w.property.1).empty_grade
    rw [ha,put_one] at h1
    rw [hb,put_one] at h2
    rw [ha,hb,constants_commute g 0 0 a b h1 h2]
  have h := jacobi₀ 0 p v.val w.val x.val
  rw [e,zero_add,show comm 0 p 0 x.val = 0 by simp [comm],zero_add] at h
  exact h

#print axioms jacobi₀
#print axioms ad_bracket
#print axioms ad_add
#print axioms ad_comm
end HigherReconstruction.Characteristic.AlgebraBar
end
