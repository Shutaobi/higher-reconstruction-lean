import HigherReconstruction.DiagonalAngularFaceParametric

/-! The actual ordered S2 collision labels in Kontsevich §5.2.1:
any chosen aerial subset and the specified consecutive ground block,
with stable interior and at least one point outside. The empty real
block retains its gap index. This classifies labels, not the entire
semantic manifold with corners. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
set_option maxHeartbeats 1450000

def cfKontsevichGroundBlock31 (m l n : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun j => l ≤ j.val ∧ j.val < l+n)

theorem cfKontsevichGroundBlock_mem31 {m l n : ℕ} (j : Fin m) :
    j ∈ cfKontsevichGroundBlock31 m l n ↔ l ≤ j.val ∧ j.val < l+n := by
  simp [cfKontsevichGroundBlock31]

def cfKontsevichGroundBlock_equiv31 {m l n : ℕ} (h : l+n≤m) :
    Fin n ≃ ↥(cfKontsevichGroundBlock31 m l n) where
  toFun i :=
    have hi := i.isLt
    ⟨⟨l+i.val,by omega⟩,(cfKontsevichGroundBlock_mem31 _).mpr (by
      change l≤l+i.val ∧ l+i.val<l+n
      constructor <;> omega)⟩
  invFun j :=
    have hb := (cfKontsevichGroundBlock_mem31 j.val).mp j.property
    ⟨j.val.val-l,by omega⟩
  left_inv i := by
    apply Fin.ext
    change l+i.val-l=i.val
    omega
  right_inv j := by
    have hb := (cfKontsevichGroundBlock_mem31 j.val).mp j.property
    apply Subtype.ext
    apply Fin.ext
    change l+(j.val.val-l)=j.val.val
    omega

theorem cfKontsevichGroundBlock_card31 {m l n : ℕ} (h : l+n≤m) :
    (cfKontsevichGroundBlock31 m l n).card=n := by
  have e := Fintype.card_congr (cfKontsevichGroundBlock_equiv31 h)
  simpa only [Fintype.card_fin,Fintype.card_coe] using e.symm

structure CFKontsevichOrderedS2Label31 (b m : ℕ) where
  aerials : Finset (Fin (b+1))
  before : ℕ
  length : ℕ
  block_bound : before+length ≤ m
  inside_stable : 2 ≤ 2*aerials.card+length
  proper : aerials.card+length < b+1+m

theorem cfKontsevichS2Label_ext31 {b m : ℕ} {p q : CFKontsevichOrderedS2Label31 b m}
    (e : p.aerials=q.aerials) (f : p.before=q.before) (g : p.length=q.length) : p=q := by
  cases p
  cases q
  simp_all

#print axioms cfKontsevichGroundBlock_mem31
#print axioms cfKontsevichGroundBlock_card31
#print axioms cfKontsevichS2Label_ext31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
