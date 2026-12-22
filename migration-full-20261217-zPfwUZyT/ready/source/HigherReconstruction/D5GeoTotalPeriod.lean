import HigherReconstruction.D5GeoTotalParts

/-! The total cohomology is a direct sum, not a product. We use that
fact to control the kernel of specialization of a central period. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide
  HigherReconstruction.Periodic HigherReconstruction.BarCoderivation
universe u
variable {K : Type u} [Field K] {A L L' : AlgebraDG K}

theorem total_induction (P : Total L → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (single : ∀ i a, P (embed L i a))
    (z : Total L) : P z := by
  classical
  obtain ⟨x,rfl⟩ := class_surj L z
  letI := L.valid.grading.chooseDecomposition
  let s := (DirectSum.decompose L.W x.val).support
  have e : (∑ i ∈ s, inCycles L i (cut L i x)) = x := by
    apply Subtype.ext
    change (cycles L).val _ = x.val
    rw [map_sum]
    exact DirectSum.sum_support_decompose L.W x.val
  have h (t : Finset ℤ) : P (∑ i ∈ t, classOf L (inCycles L i (cut L i x))) := by
    induction t using Finset.induction_on with
    | empty => rwa [Finset.sum_empty]
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact add _ _ (single i (cls L i (cut L i x))) ih
  have q := h s
  rwa [← map_sum,e] at q

theorem bounded (x : Total L) :
    ∃ lo hi : ℤ, ∀ i, i < lo ∨ hi < i → piece L i x = 0 := by
  induction x using total_induction with
  | zero => exact ⟨0,0,fun i _ => map_zero _⟩
  | add x y hx hy =>
    obtain ⟨l,u,h⟩ := hx
    obtain ⟨m,v,g⟩ := hy
    exact ⟨min l m,max u v,fun i t => by rw [map_add,h i (by omega),g i (by omega),zero_add]⟩
  | single n a => exact ⟨n,n,fun i h => miss (by omega) a⟩

theorem homogeneous {i j n : ℤ} (a : H L i) (b : H L j) (e : i+j=n) :
    ∃ c, embed L n c = embed L i a * embed L j b := by
  obtain ⟨x,rfl⟩ := cls_surj L i a
  obtain ⟨y,rfl⟩ := cls_surj L j b
  exact ⟨_,embed_product x y e⟩

theorem shifted {i : ℤ} (a : H L i) (j : ℤ) (x : Total L) :
    piece L j (embed L i a*x) = embed L i a * piece L (j-i) x := by
  induction x using total_induction with
  | zero => rw [mul_zero,map_zero,map_zero,mul_zero]
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
  | single n b =>
    obtain ⟨c,hc⟩ := homogeneous a b rfl
    by_cases h : n = j-i
    · subst n
      rw [hit]
      exact (congrArg (piece L j) (homogeneous a b (show i+(j-i)=j by omega)).choose_spec.symm).trans
        ((hit _ _).trans (homogeneous a b (show i+(j-i)=j by omega)).choose_spec)
    rw [← hc,miss (by omega : i+n ≠ j),miss h,mul_zero]

structure Period (L : AlgebraDG K) extends PeriodUnit L 2 where
  central : ∀ i : ℤ, ∀ a : Cy L i, ∃ y ∈ L.W (i+1), L.d y=x.val*a.val-a.val*x.val

namespace Period
variable (p : Period L)

def U : Total L := embed L 2 (cls L 2 p.x)
def V : Total L := embed L (-2) (cls L (-2) p.y)

theorem UV : p.U * p.V = 1 := by
  rw [U,V,← embed_product p.x p.y (show 2 + (-2:ℤ)=0 by decide),
    product_one _ _ _ p.xy,embed_unit]

theorem VU : p.V * p.U = 1 := by
  rw [U,V,← embed_product p.y p.x (show (-2:ℤ)+2=0 by decide),
    product_one _ _ _ p.yx,embed_unit]

theorem commute (z : Total L) : p.U*z=z*p.U := by
  induction z using total_induction with
  | zero => rw [mul_zero,zero_mul]
  | add x y hx hy => rw [mul_add,add_mul,hx,hy]
  | single i a =>
    obtain ⟨b,rfl⟩ := cls_surj L i a
    obtain ⟨y,_,hy⟩ := p.central i b
    rw [U,embed_cls,embed_cls,← map_mul,← map_mul,class_eq]
    exact ⟨y,hy⟩

theorem mono (x : Total L) (eq : p.U*x=0) : x=0 := by
  have h := congrArg (p.V * ·) eq
  change p.V * (p.U * x) = p.V * 0 at h
  rwa [← mul_assoc,VU,one_mul,mul_zero] at h
end Period

end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
