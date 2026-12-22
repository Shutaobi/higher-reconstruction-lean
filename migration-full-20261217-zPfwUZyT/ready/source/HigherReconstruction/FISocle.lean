import HigherReconstruction.FGCompare

/-!
# A nonzero socle forces all finite-pd modules to be free
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


namespace Depth
variable [IsLocalRing S]

def HasSocle (S : Type u) [CommRing S] [IsLocalRing S] : Prop :=
  ∃ a : S, a ≠ 0 ∧ ∀ r ∈ maximalIdeal S, r * a = 0

theorem killed_in_m [Module.Free S F] [Module.Finite S F] {a : S} (ha : a ≠ 0)
    {y : F} (hy : a • y = 0) : y ∈ mf S F := by
  obtain ⟨n,b,c,_,_,e⟩ := Module.Finite.exists_comp_eq_id_of_projective S F
  have hx : b (c y) = y := LinearMap.congr_fun e y
  rw [←hx,←Finset.univ_sum_single (c y),map_sum]
  apply Submodule.sum_mem
  intro j _
  have h : c y j ∈ maximalIdeal S := by
    intro hu
    apply ha
    apply (show IsUnit (c y j) from hu).mul_left_cancel
    rw [mul_zero,mul_comm]
    exact congrFun ((map_smul c a y).symm.trans ((congrArg c hy).trans (map_zero c))) j
  have he : Pi.single j (c y j) = c y j • (Pi.single j 1 : Fin n → S) := by
    funext k
    simp only [Pi.single_apply,Pi.smul_apply,smul_eq_mul]
    split <;> simp
  rw [he,map_smul]
  exact Submodule.smul_mem_smul h Submodule.mem_top

theorem socle_extension [Module.Free S N] [Module.Finite S N]
    (h : HasSocle S) (e : Slice S N F M) : e.Extends (S ⧸ maximalIdeal S) := by
  obtain ⟨a,ha,h⟩ := h
  apply residue_ext e
  intro n hn
  apply killed_in_m ha
  apply e.inj
  rw [map_smul,map_zero]
  exact Submodule.smul_induction_on (p:=fun x => a • x = 0) hn
    (fun r hr z _ => by dsimp only;rw [←mul_smul,mul_comm,h r hr,zero_smul])
    (fun x y hx hy => by dsimp only at *;rw [smul_add,hx,hy,add_zero])

theorem socle_free [IsNoetherianRing S] [Module.Finite S M] (h : HasSocle S) {n : ℕ} (b : Bound S n M) :
    Module.Free S M := by
  induction n generalizing M with
  | zero => rw [Bound] at b;exact b
  | succ n ih =>
    obtain ⟨k,p,hp⟩ := Module.Finite.exists_fin' S M
    letI := ih (bound_step b (cover p hp))
    exact (cover p hp).free (socle_extension h _)

#print axioms socle_free
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

