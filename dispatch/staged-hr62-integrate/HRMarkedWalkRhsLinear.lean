import HigherReconstruction.DiagonalWalkRecursion
import HigherReconstruction.HRMarkedWalkPointwiseLinear

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {r p q n : ℤ} {x y z j x₀ : S}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

private theorem twistMix {E : Type*} [AddCommGroup E] [Module k E]
    (a b : k) (n : ℤ) (x y : E) :
    twist n (a • x + b • y) = a • twist n x + b • twist n y := by
  by_cases h : n % 2 = 0 <;> simp [twist,h,neg_add,smul_neg]

private theorem frontMix (a b : k) (f g : TermsAt L r)
    (u : Walk L x y) (h : u.deg+r+1=n) :
    front (auditTermMix a b f g) u h = a • front f u h + b • front g u h := by
  cases u with
  | nil => simp only [front_nil,smul_zero,zero_add]
  | cons j u => simp only [front_cons,auditTermMix,map_add,map_smul,twistMix]

private theorem insideMix (a b : k) (f g : TermsAt L r)
    (v : Walk L y z) (z₀ : (L.hom j y).X p) (u : Walk L x j)
    (h : v.deg+(p-1+u.deg)+r+1=n) :
    inside (auditTermMix a b f g) v z₀ u h =
      a • inside f v z₀ u h + b • inside g v z₀ u h := by
  simp only [inside,Slot,auditTermMix,twistMix,neg_add,smul_neg]

private theorem collapseMix (a b : k) (f g : TermsAt L r)
    (v : Walk L y z) (z₀ : (L.hom j y).X p) (z₁ : (L.hom x₀ j).X q)
    (u : Walk L x x₀) (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    collapse (auditTermMix a b f g) v z₀ z₁ u h =
      a • collapse f v z₀ z₁ u h + b • collapse g v z₀ z₁ u h := by
  simp only [collapse,Slot,auditTermMix,twistMix]

private theorem finalMix (a b : k) (f g : TermsAt L r)
    (v : Walk L y z) (z₀ : (L.hom x y).X p) (h : v.deg+(p-1+0)+r+1=n) :
    finalFace (auditTermMix a b f g) v z₀ h =
      a • finalFace f v z₀ h + b • finalFace g v z₀ h := by
  simp only [finalFace,auditTermMix,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,twistMix,neg_add,smul_neg]

private theorem followingMix (a b : k) (f g : TermsAt L r)
    (v : Walk L y z) (z₀ : (L.hom j y).X p) (u : Walk L x j)
    (h : v.deg+(p-1+u.deg)+r+1=n) :
    following (auditTermMix a b f g) v z₀ u h =
      a • following f v z₀ u h + b • following g v z₀ u h := by
  cases u with
  | nil => simpa only [following_nil] using finalMix a b f g v z₀ h
  | cons z₁ u => simpa only [following_cons] using collapseMix a b f g v z₀ z₁ u h

private theorem scanMix (a b : k) (f g : TermsAt L r)
    (v : Walk L y z) (u : Walk L x y) (h : v.deg+u.deg+r+1=n) :
    scan (auditTermMix a b f g) v u h =
      a • scan f v u h + b • scan g v u h := by
  induction u with
  | nil => simp only [scan_nil,smul_zero,zero_add]
  | cons c u ih =>
    simp only [scan_cons,insideMix,followingMix,ih,smul_add,add_assoc,add_left_comm,add_comm]

theorem audit_rhs_term_mix (a b : k) (f g : TermsAt L r)
    (u : Walk L x y) (h : u.deg+r+1=n) :
    rhs (auditTermMix a b f g) u h = a • rhs f u h + b • rhs g u h := by
  simp only [rhs,frontMix,scanMix,smul_add,add_assoc,add_left_comm,add_comm]

#print axioms audit_rhs_term_mix
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
