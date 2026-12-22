import HigherReconstruction.DiagonalPaintTaylor

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights
open Prism
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {W : Prism.Odd D} {t : k}
    {B : Table.{u,max u v,0} k Bool} {x y z m : Bool}
    {p q n : ℤ}
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

namespace Palette
variable (R : Palette B W t)

theorem assoc (u : Walk B z m) (v : Walk B y z) (w : Walk B x y) :
    (u.append v).append w = u.append (v.append w) := by
  induction u with
  | nil => rfl
  | cons _ _ ih => rw [Walk.append_cons,Walk.append_cons,Walk.append_cons,ih]

theorem atom_ext (f h : (B.hom x y).X p →ₗ[k] L k A)
    (e : ∀ a i, R.enc x y p a = letter₀ k i → f a = h a)
    (a : (B.hom x y).X p) : f a = h a := by
  let E := R.enc x y p
  obtain ⟨H,hH⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (R.inj _ _ _))
  have inv (b) : H (E b) = b := LinearMap.congr_fun hH b
  have ex : E a = ∑ i ∈ (E a).support, (E a i) • letter₀ k i := by
    simpa only [Finsupp.sum,letter₀,Finsupp.smul_single,smul_eq_mul,mul_one]
      using (Finsupp.sum_single (E a)).symm
  rw [← inv a,ex,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have v := R.grade a i hi
  obtain ⟨b,hb⟩ := R.onto x y p (letter₀ k i) (by rw [← v];exact atom_grade _ _)
  change E b = _ at hb
  rw [map_smul,map_smul,map_smul,← hb,inv,e _ _ hb]

variable (c : Walk.Cycle B 0)

theorem value_at (u : Walk B x y) (h : u.deg+0=n) :
    R.enc x y n (c.terms u h) = R.value c u := by
  have a : u.deg = n := by omega
  cases a; rfl

theorem extend_slot (v : Walk B y z) (u : Walk B x m) (p : ℤ)
    (e : ∀ (a : (B.hom m y).X p) i, R.enc m y p a = letter₀ k i →
        ev (R.terms c) z (R.path (v.append (.cons a u))) =
          R.value c (v.append (.cons a u))) (a : (B.hom m y).X p) :
    ev (R.terms c) z (R.path (v.append (.cons a u))) =
      R.value c (v.append (.cons a u)) := by
  have L := ev_slots (R.terms c) z (R.path v) (R.path u) m
  let f : (B.hom m y).X p →ₗ[k] _ :=
    { toFun := fun b => ev (R.terms c) z (R.path v ++ (R.enc m y p b,m)::R.path u)
      map_add' := fun b d => by rw [map_add];exact L.add _ _
      map_smul' := fun s b => by rw [map_smul];exact L.smul _ _ }
  obtain ⟨T,hT⟩ := c.linear (p:=p) v u (add_zero _)
  let h := (R.enc x z _).comp T
  have hf (b) : f b = ev (R.terms c) z (R.path (v.append (.cons b u))) := by
    rw [path_append,path_cons];rfl
  have hh (b) : h b = R.value c (v.append (.cons b u)) := by
    dsimp only [h,LinearMap.comp_apply]
    rw [← hT,Walk.Slot,R.value_at]
  rw [← hf,← hh]
  apply R.atom_ext
  intro b i hi
  rw [hf,hh,e b i hi]

theorem terms_eval (u : Walk B x y) :
    ev (R.terms c) y (R.path u) = R.value c u := by
  suffices ∀ {z} (v : Walk B y z), Pure (R.path v) →
      ev (R.terms c) z (R.path (v.append u)) = R.value c (v.append u)
    from this (.nil y) (by simp [Pure])
  induction u with
  | nil =>
    intro z v hv
    apply R.terms_pure
    rwa [path_append,path_nil,List.append_nil]
  | @cons j l p a u ih =>
    intro z v hv
    apply R.extend_slot
    intro b i hi
    have h := ih (v.append (.cons b (.nil j))) (by
      rw [path_append,path_cons,path_nil,hi]; exact hv.snoc _ _)
    rwa [assoc,Walk.append_cons,Walk.append_nil] at h

#print axioms atom_ext
#print axioms terms_eval

end Palette
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end
