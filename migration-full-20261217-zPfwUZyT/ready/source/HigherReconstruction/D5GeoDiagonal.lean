import HigherReconstruction.D5GeoWeylShadow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# The coordinate-line involutions are characteristic

An even sign change fixing one coordinate has order dividing two.
Its conjugate by a Weyl element is again diagonal, hence commutes
with the original involution. A linear normalizer carries this
calculation to the five-coordinate permutation shadow.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

variable {K : Type*} [Field K]


def sign (i : Index) : Vec K := fun j => if j=i then 1 else -1

theorem sign_sq (i j : Index) : (sign i j : K)^2 = 1 := by
  unfold sign; split <;> simp

theorem sign_even (i : Index) : (∏ j, (sign i j : K)) = 1 := by
  rw [Fin.prod_univ_five]
  fin_cases i <;> simp (config := {decide := true}) [sign]

def flipVec (i : Index) (v : Vec K) : Vec K := fun j => sign i j * v j

theorem flip_twice (i : Index) (v : Vec K) : flipVec i (flipVec i v) = v := by
  funext j
  rw [flipVec,flipVec,← mul_assoc,← pow_two,sign_sq,one_mul]

def flip (i : Index) : GL K where
  toFun := flipVec i
  invFun := flipVec i
  left_inv := flip_twice i
  right_inv := flip_twice i
  map_add' a b := by ext j; exact mul_add _ _ _
  map_smul' a v := by ext j; exact mul_left_comm _ _ _

theorem flip_apply (i : Index) (v : Vec K) (j : Index) :
    flip i v j = sign i j * v j := rfl

theorem flip_basis (i j : Index) : flip i (basis j : Vec K) = (sign i j : K) • basis j := by
  funext k
  rw [flip_apply,Pi.smul_apply,smul_eq_mul]
  by_cases e : k = j
  · rw [e]
  · simp [basis,e]

theorem flip_weyl (i : Index) : WeylMap (flip i (K:=K)) :=
  ⟨Equiv.refl _,sign i,sign_sq i,sign_even i,flip_basis i⟩

theorem decompose (v : Vec K) : v = ∑ i, v i • (basis i : Vec K) := by
  funext j
  simp [Finset.sum_apply,basis]

theorem diagonal_commute {F G : GL K}
    (hf : Shadow F (Equiv.refl _)) (hg : Shadow G (Equiv.refl _))
    (v : Vec K) : F (G v) = G (F v) := by
  rw [decompose v,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨a,_,ha⟩ := hf i
  obtain ⟨b,_,hb⟩ := hg i
  simp only [Equiv.refl_apply] at ha hb
  simp only [map_smul,ha,hb]
  rw [smul_comm a b]

theorem conj_apply (L F : GL K) (v : Vec K) : conj L F v = L (F (L.symm v)) := rfl

theorem conj_inverse (L F : GL K) (v : Vec K) :
    (conj L F).symm v = L (F.symm (L.symm v)) := rfl

theorem conj_on (L F : GL K) (v : Vec K) : conj L F (L v) = L (F v) := by
  rw [conj_apply,LinearEquiv.symm_apply_apply]

theorem conjugate_flip {G : GL K} (hg : WeylMap G) (i : Index) :
    Shadow (conj G (flip i)) (Equiv.refl _) := by
  obtain ⟨q,ε,hε,_,h⟩ := hg
  intro j
  obtain ⟨l,rfl⟩ := q.surjective j
  have e : G.symm (basis (q l)) = ε l • (basis l : Vec K) := by
    apply G.injective
    rw [LinearEquiv.apply_symm_apply,map_smul,h,smul_smul,← pow_two,hε,one_smul]
  refine ⟨sign i l,sign_ne (sign_sq i l),?_⟩
  rw [conj_apply,e,map_smul,flip_basis,map_smul,map_smul,h,smul_comm (ε l),
    smul_smul (ε l),← pow_two,hε,one_smul,Equiv.refl_apply]

theorem diagonal_image {L : GL K} (hL : Normalizes L) (i : Index) :
    Shadow (conj L (flip i)) (Equiv.refl _) := by
  let F := conj L (flip i)
  obtain ⟨p,hp⟩ := (hL.1 _ (flip_weyl i)).shadow
  have inv : ∀ v, F (F v) = v := by
    intro v
    unfold F
    rw [conj_apply,conj_apply,LinearEquiv.symm_apply_apply,show flip i (flip i (L.symm v)) = L.symm v from flip_twice _ _,
      LinearEquiv.apply_symm_apply]
  have D : Shadow (flip i (K:=K)) (Equiv.refl _) :=
    fun j => ⟨_,sign_ne (sign_sq i j),flip_basis i j⟩
  have comm (q : Equiv.Perm Index) (v : Vec K) :
      F (conj (perm q) F v) = conj (perm q) F (F v) := by
    have e := diagonal_commute D (conjugate_flip (hL.2 _ (perm_weyl q)) i) (L.symm v)
    apply L.symm.injective
    unfold F
    simpa only [conj_apply,conj_inverse,LinearEquiv.symm_symm,
      LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply] using e
  have pe : p = Equiv.refl _ := Equiv.ext (shadow_id p (hp.involution inv)
    (fun q => hp.commute (hp.conjugate_perm q) (comm q)))
  exact pe ▸ hp

end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
