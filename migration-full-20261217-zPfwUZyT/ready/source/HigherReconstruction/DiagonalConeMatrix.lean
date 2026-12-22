import HigherReconstruction.DiagonalAcyclic

/-! # A block triangular map between cones detects only its diagonal blocks -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}

variable {B : Cochain.{u,v} Λ} {f : Chain C D} {g : Chain B E}
variable (p : Chain C B) (q₀ : Chain D E)
    (c : Chain (mappingCone f) (mappingCone g))
    (left : ∀ n x, c.app n (x,0) = (q₀.app n x,0))
    (right : ∀ n x, (c.app n x).2 = p.app (n+1) x.2)

include left in
theorem matrix_left (hq : Quasi q₀) (n : ℤ) (x : E.X (n+1)) (y : D.X (n+1+1))
    (h : (mappingCone c).d (n+1) ((x,0),(y,0)) = 0) :
    ∃ w, (mappingCone c).d n w = ((x,0),(y,0)) := by
  have h₁ : E.d (n+1) x + g.app (n+1+1) 0 + (c.app (n+1+1) (y,0)).1 = 0 :=
    congrArg (fun z => z.1.1) h
  have h₂ : -(D.d (n+1+1) y + f.app (n+1+1+1) 0) = 0 :=
    congrArg (fun z => z.2.1) h
  rw [left,map_zero,add_zero] at h₁
  rw [map_zero,add_zero] at h₂
  obtain ⟨a,ha⟩ := acyclic_cone q₀ hq n (x,y) (Prod.ext h₁ h₂)
  refine ⟨((a.1,0),(a.2,0)),?_⟩
  change (((show (mappingCone g).X (n+1) from (E.d n a.1 + g.app (n+1) 0,-B.d (n+1) 0)) + c.app (n+1) (a.2,0)),
    -(D.d (n+1) a.2 + f.app (n+1+1) 0,-C.d (n+1+1) 0)) = _
  rw [left,map_zero,map_zero,map_zero,map_zero,neg_zero,neg_zero,add_zero,add_zero]
  have h₁' : E.d n a.1 + q₀.app (n+1) a.2 = x := congrArg Prod.fst ha
  have h₂' : -D.d (n+1) a.2 = y := congrArg Prod.snd ha
  exact Prod.ext (Prod.ext h₁' (zero_add _)) (Prod.ext h₂' neg_zero)

include left right in
theorem matrix_quasi (hp : Quasi p) (hq : Quasi q₀) : Quasi c := by
  apply quasi_of_acyclic
  intro n z hz
  have h₁ : -B.d (n+1+1) z.1.2 + (c.app (n+1+1) z.2).2 = 0 :=
    congrArg (fun v => v.1.2) hz
  have h₂ : -(-C.d (n+1+1+1) z.2.2) = 0 :=
    congrArg (fun v => v.2.2) hz
  rw [right] at h₁
  obtain ⟨a,ha⟩ := acyclic_cone p hp (n+1) (z.1.2,-z.2.2) (Prod.ext
    (by
      change B.d (n+1+1) z.1.2 + p.app (n+1+1+1) (-z.2.2) = 0
      rw [map_neg,neg_add_eq_zero.mp h₁,add_neg_cancel])
    (by change -C.d _ (-z.2.2) = 0;rw [map_neg,h₂]))
  let w : (mappingCone c).X n := ((0,-a.1),(0,a.2))
  have e₁ : ((mappingCone c).d n w).1.2 = z.1.2 := by
    change -B.d (n+1) (-a.1) + (c.app (n+1) (0,a.2)).2 = z.1.2
    rw [right,map_neg,neg_neg]
    exact congrArg Prod.fst ha
  have e₂ : ((mappingCone c).d n w).2.2 = z.2.2 := by
    change -(-C.d (n+1+1) a.2) = _
    rw [neg_neg]
    exact neg_injective (congrArg Prod.snd ha)
  let r := z - (mappingCone c).d n w
  have er : r = ((r.1.1,0),(r.2.1,0)) :=
    Prod.ext (Prod.ext rfl (sub_eq_zero.mpr e₁.symm)) (Prod.ext rfl (sub_eq_zero.mpr e₂.symm))
  have hr : (mappingCone c).d (n+1) r = 0 := by
    rw [show r = z - (mappingCone c).d n w from rfl,map_sub,hz,(mappingCone c).dd,sub_zero]
  rw [er] at hr
  obtain ⟨u,hu⟩ := matrix_left q₀ c left hq n r.1.1 r.2.1 hr
  refine ⟨u+w,?_⟩
  rw [map_add,hu,← er]
  exact sub_add_cancel _ _

#print axioms matrix_quasi
end
end HigherReconstruction.DiagonalEnriched
