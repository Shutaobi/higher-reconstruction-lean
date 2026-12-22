import HigherReconstruction.D5GeoPeriodQuotient

/-! Each ordinary degree projects isomorphically onto the entire piece
of the same parity in H/(u−1). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide
  HigherReconstruction.Periodic HigherReconstruction.BarCoderivation
universe u
variable {K : Type u} [Field K] {A L L' : AlgebraDG K}

namespace Period
variable (p : Period L)


set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 720000
local instance totalRing (L : AlgebraDG K) : Ring (Total L) := inferInstance
local instance totalAlg (L : AlgebraDG K) : Algebra K (Total L) := inferInstance
local instance totalModule (L : AlgebraDG K) : Module K (Total L) := inferInstance
local instance foldRing (p : Period L) : Ring p.Target := inferInstance
local instance foldAlg (p : Period L) : Algebra K p.Target := inferInstance
local instance foldModule (p : Period L) : Module K p.Target := inferInstance

def G (i : ℤ) : Submodule K p.Target := LinearMap.range (p.π i)

theorem G_multiply {i j k : ℤ} {x y : p.Target}
    (hx : x ∈ p.G i) (hy : y ∈ p.G j) (e : i+j=k) : x*y ∈ p.G k := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨v,hv⟩ := homogeneous a b e
  exact ⟨v,by rw [π_apply,π_apply,π_apply,hv,map_mul]⟩

theorem periodic (n : ℤ) : p.G (n+2) = p.G n := by
  have pos : (1 : p.Target) ∈ p.G 2 := ⟨cls L 2 p.x,p.fold_period⟩
  have neg : (1 : p.Target) ∈ p.G (-2) := ⟨cls L (-2) p.y,p.fold_inverse⟩
  apply le_antisymm
  · intro a ha
    simpa only [mul_one] using p.G_multiply ha neg (show n+2+ -2 = n by omega)
  · intro a ha
    simpa only [mul_one] using p.G_multiply ha pos rfl

theorem all_periods (n q : ℤ) : p.G (n+2*q) = p.G n := by
  induction q using Int.induction_on with
  | zero => rw [mul_zero,add_zero]
  | succ q ih => rw [mul_add,mul_one,← add_assoc,p.periodic,ih]
  | pred q ih =>
    rw [← p.periodic (n + 2 * _)]
    convert ih using 2
    omega

theorem parity (i : ℤ) : p.G i = p.G (i%2) := by
  have h := p.all_periods (i%2) (i/2)
  rwa [Int.emod_add_mul_ediv] at h

theorem split (z : p.Target) : ∃ x ∈ p.G 0, ∃ y ∈ p.G 1, z=x+y := by
  obtain ⟨u,rfl⟩ := p.fold_surj z
  induction u using total_induction with
  | zero => exact ⟨0,(p.G _).zero_mem,0,(p.G _).zero_mem,by rw [map_zero,add_zero]⟩
  | add a b ha hb =>
    obtain ⟨x,hx,y,hy,ea⟩ := ha
    obtain ⟨v,hv,w,hw,eb⟩ := hb
    exact ⟨x+v,(p.G _).add_mem hx hv,y+w,(p.G _).add_mem hy hw,
      (map_add p.fold.toRingHom a b).trans (by change p.fold a + p.fold b = _; rw [ea,eb,add_add_add_comm])⟩
  | single i a =>
    have h : p.fold (embed L i a) ∈ p.G i := ⟨a,rfl⟩
    rw [p.parity] at h
    rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with e|e
    · rw [e] at h
      exact ⟨_,h,0,(p.G _).zero_mem,(add_zero _).symm⟩
    · rw [e] at h
      exact ⟨0,(p.G _).zero_mem,_,h,(zero_add _).symm⟩

theorem separated (z : p.Target) (e : z ∈ p.G 0) (o : z ∈ p.G 1) : z=0 := by
  obtain ⟨x,rfl⟩ := e
  obtain ⟨y,hy⟩ := o
  rw [p.separation x y hy.symm,map_zero]

def project (i : ℤ) : H L i ≃ₗ[K] p.G (i%2) :=
  LinearEquiv.ofBijective ((p.π i).codRestrict _ (fun a => by
    rw [← p.parity]
    exact ⟨a,rfl⟩)) (by
      refine ⟨fun _ _ h => p.π_injective i (congrArg Subtype.val h),?_⟩
      rintro ⟨y,hy⟩
      rw [← p.parity] at hy
      obtain ⟨x,hx⟩ := hy
      exact ⟨x,Subtype.ext hx⟩)

theorem project_val (i : ℤ) (x : H L i) : (p.project i x).val = p.π i x := rfl

end Period

end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
