import HigherReconstruction.D5GeoMoment

/-! # The five oriented vertex equations -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

variable {R : Type*} [CommRing R]
open Edge

theorem left_term (i : V) (a : Edge) :
    e i * (term a : Paths R) =
      (if i = src a then arrow a * arrow (rev a) else 0) -
      (if i = src (rev a) then arrow (rev a) * arrow a else 0) := by
  rw [term,mul_sub,← mul_assoc,← mul_assoc,left_arrow,left_arrow,ite_mul,ite_mul,zero_mul,zero_mul]

theorem left_diag (i : V) (b : Weyl.Vec R) :
    e i * diag b = b i • e i := by
  simp only [diag,mul_add,mul_smul_comm,orthogonal]
  fin_cases i <;> simp

variable (I : Ideal R) (b : Weyl.Vec R)

def vtx (i : V) : A I b := π I b (e i)
def arr (a : Edge) : A I b := π I b (arrow a)

theorem arr_apply (a : Edge) : π I b (arrow a) = arr I b a := rfl

theorem vtx_mul (i j : V) : vtx I b i * vtx I b j = if i = j then vtx I b i else 0 := by
  rw [vtx,vtx,← map_mul,orthogonal,apply_ite (π I b),map_zero]

theorem vtx_one : vtx I b 0 + vtx I b 1 + vtx I b 2 + vtx I b 3 + vtx I b 4 = 1 := by
  simp only [vtx,← map_add,one,map_one]

theorem vtx_arr (i : V) (a : Edge) :
    vtx I b i * arr I b a = if i = src a then arr I b a else 0 := by
  rw [vtx,arr,← map_mul,left_arrow,apply_ite (π I b),map_zero]

theorem arr_vtx (a : Edge) (i : V) :
    arr I b a * vtx I b i = if i = src (rev a) then arr I b a else 0 := by
  rw [arr,vtx,← map_mul,right_arrow,apply_ite (π I b),map_zero]

theorem corner (i : V) : π I b (e i * μ) = Weyl.momentE b i • vtx I b i := by
  rw [map_mul,equation,← map_mul,left_diag,map_smul,vtx]

theorem first :
    arr I b u₁ * arr I b v₁ = (b 0-b 1) • vtx I b 0 := by
  have h := corner I b 0
  simp [μ,mul_add,left_term,src,rev,Weyl.momentE,arr_apply] at h
  exact h

theorem second :
    arr I b u₂ * arr I b v₂ - arr I b v₁ * arr I b u₁ = (b 1-b 2) • vtx I b 1 := by
  have h := corner I b 1
  simp [μ,mul_add,left_term,src,rev,Weyl.momentE,arr_apply] at h
  rw [sub_eq_neg_add]; exact h

theorem fork :
    arr I b Edge.plus * arr I b qplus + arr I b Edge.minus * arr I b qminus -
      arr I b v₂ * arr I b u₂ = (b 2-b 3) • vtx I b 2 := by
  have h := corner I b 2
  simp [μ,mul_add,left_term,src,rev,Weyl.momentE,arr_apply] at h
  rw [sub_eq_neg_add,← add_assoc];exact h

theorem shortPlus :
    arr I b qplus * arr I b Edge.plus = -(b 3-b 4) • vtx I b 3 := by
  have h := corner I b 3
  simp [μ,mul_add,left_term,src,rev,Weyl.momentE,arr_apply] at h
  rw [neg_smul,← h,neg_neg]

theorem shortMinus :
    arr I b qminus * arr I b Edge.minus = -(b 3+b 4) • vtx I b 4 := by
  have h := corner I b 4
  simp [μ,mul_add,left_term,src,rev,Weyl.momentE,arr_apply] at h
  rw [neg_smul,← h,neg_neg]


end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
