import HigherReconstruction.HHCellCone

/-!
# K-projectivity of each finite dg-cell extension

The primitive on X is supplied by K-projectivity. Its value on the
new generator must solve one equation in an acyclic target. We verify
this equation including the Koszul signs on arbitrary right multiples.
-/
namespace HigherReconstruction.HHCells
open HHBarMap HHArityCone BarMarked BarCoderivation BarDesuspension BarTriangular
noncomputable section
universe u
variable {k A R Q X Y S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q}

namespace Cell
variable {V : Target P X} {j : ℤ} (a : Cell V j)
variable (B : Target P Y) (p : ℤ)

def extend (g : X →ₗ[k] Y) (y : Y) : X × Q →ₗ[k] Y :=
  (g.comp (LinearMap.fst k X Q)) + ((B.action.act.flip y).comp (LinearMap.snd k X Q))

theorem extend_at (g : X →ₗ[k] Y) (y : Y) (z : X × Q) :
    extend B g y z = g z.1 + B.action.act z.2 y := rfl

theorem extend_hom {g : X →ₗ[k] Y} (hg : V.GrMap B p g) {y : Y} (hy : y ∈ B.weight (j+p)) :
    a.cone.GrMap B p (extend B g y) := by
  constructor
  · intro z q
    simp only [extend_at,cone_act,hg.1,B.action.mul,map_add]
  · intro i z hz
    rw [extend_at]
    refine Submodule.add_mem _ (hg.2 i _ hz.1) ?_
    rw [show i+p=j+p+(i-j) by omega]
    exact B.act_weight hy hz.2

theorem solve (acyclic : B.Acyclic) (f : X × Q →ₗ[k] Y)
    (hf : a.cone.GrMap B p f)
    (closed : ∀ z, B.δ (f z) = koszulSign k p • f (a.cone.δ z))
    {g : X →ₗ[k] Y} (hg : V.GrMap B (p-1) g)
    (e : ∀ x, B.δ (g x) - koszulSign k (p-1) • g (V.δ x) = f (x,0)) :
    ∃ y ∈ B.weight (j+(p-1)), B.δ y = f (0,1) + koszulSign k (p-1) • g a.x := by
  have ha := e a.x
  rw [a.closed,map_zero,smul_zero,sub_zero] at ha
  rw [← add_sub_assoc]
  apply acyclic
  · apply Submodule.add_mem _ (hf.2 j _ a.gen_wt)
    apply Submodule.smul_mem
    simpa only [show j+1+(p-1) = j+p by omega] using hg.2 _ _ a.wt
  · have h : koszulSign k p = -koszulSign k (p-1) := by rw [neg_sign, sub_add_cancel]
    rw [map_add,map_smul,ha,closed,a.gen_d,h,neg_smul,neg_add_cancel]

theorem fill (f : X × Q →ₗ[k] Y) (hf : a.cone.GrMap B p f)
    {g : X →ₗ[k] Y} (hg : V.GrMap B (p-1) g)
    (e : ∀ x, B.δ (g x) - koszulSign k (p-1) • g (V.δ x) = f (x,0))
    {y : Y} (hy : y ∈ B.weight (j+(p-1))) (dy : B.δ y = f (0,1) + koszulSign k (p-1) • g a.x)
    (z : X × Q) :
    B.δ (extend B g y z) - koszulSign k (p-1) • extend B g y (a.cone.δ z) = f z := by
  have fv : f z = f (z.1,0) + B.action.act z.2 (f (0,1)) := by
    rw [← hf.1, a.gen_act, ← map_add]
    simp
  have hσ : koszulSign k (j+(p-1)) = koszulSign k (p-1) * koszulSign k j := by
    rw [koszulSign_add,mul_comm]
  rw [fv,← e,extend_at,extend_at,a.cone_δ]
  dsimp only
  rw [map_add,B.leibniz _ _ hy,dy,map_add,map_smul,hσ,mul_smul,
    map_add,hg.1,map_smul,LinearMap.smul_apply,smul_add,smul_add]
  abel

theorem kprojective (h : V.KProjective) : a.cone.KProjective := by
  intro Z _ _ L acyclic n f hf closed
  let F := f.comp (LinearMap.inl k X Q)
  have hF : V.GrMap L n F := by
    constructor
    · intro x q
      change f (V.action.act q x,0) = L.action.act q (f (x,0))
      rw [← a.base_act,hf.1]
    · exact fun i x hx => hf.2 i _ (a.base_wt hx)
  have hδ (x : X) : L.δ (F x) = koszulSign k n • F (V.δ x) := by
    change L.δ (f (x,0)) = koszulSign k n • f (V.δ x,0)
    rw [closed,base_d]
  obtain ⟨g,hg,e⟩ := h _ L acyclic n F hF hδ
  obtain ⟨y,hy,dy⟩ := a.solve L n acyclic f hf closed hg e
  exact ⟨extend L g y,a.extend_hom L _ hg hy,a.fill L n f hf hg e hy dy⟩

end Cell
end
end HigherReconstruction.HHCells
