import HigherReconstruction.MoserJetMatrix
import Mathlib.Algebra.Group.Action.Defs

/-!
# §7.1: the actual groups of automorphisms of word jets

The operation is composition of the verified finite substitutions.
The restriction maps are genuine group homomorphisms, not just
arrows between opaque types. This is the group of k-points, with no
Zariski topology or scheme representability built into the interface.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

variable {k X : Type*} [Field k]

namespace JetAut
variable {m n : ℕ}

abbrev run (F : JetAut k X n) : WordJet k X n → WordJet k X n := F.val.run

theorem ext_run (F G : JetAut k X n) (h : ∀ P, F.run P = G.run P) : F = G := by
  apply Subtype.ext
  exact JetEndo.generator_ext _ _ (fun x => h (trunc n (letter k x)))

private def identityPoint (k X : Type*) [Field k] (n : ℕ) : JetAut k X n :=
  ⟨JetEndo.ident k X n, Function.bijective_id⟩

private def compPoint (F G : JetAut k X n) : JetAut k X n :=
  ⟨F.val.comp G.val, F.property.comp G.property⟩

private def invPoint (F : JetAut k X n) : JetAut k X n := by
  let G := F.val.inverse F.property
  have l : Function.LeftInverse F.run G.run := F.val.inverse_right F.property
  have r : Function.RightInverse F.run G.run := F.val.inverse_left F.property
  exact ⟨G, l.injective, r.surjective⟩

instance pointGroup (k X : Type*) [Field k] (n : ℕ) : Group (JetAut k X n) where
  one := identityPoint k X n
  mul := compPoint
  inv := invPoint
  mul_assoc _ _ _ := ext_run _ _ (fun _ => rfl)
  one_mul _ := ext_run _ _ (fun _ => rfl)
  mul_one _ := ext_run _ _ (fun _ => rfl)
  inv_mul_cancel F := ext_run _ _ (F.val.inverse_left F.property)

@[simp] theorem one_run (P : WordJet k X n) : (1 : JetAut k X n).run P = P := rfl

@[simp] theorem mul_run (F G : JetAut k X n) (P : WordJet k X n) :
    (F * G).run P = F.run (G.run P) := rfl

@[simp] theorem inv_run_left (F : JetAut k X n) (P : WordJet k X n) :
    (F⁻¹).run (F.run P) = P := F.val.inverse_left F.property P

@[simp] theorem inv_run_right (F : JetAut k X n) (P : WordJet k X n) :
    F.run ((F⁻¹).run P) = P := F.val.inverse_right F.property P

instance pointAction (k X : Type*) [Field k] (n : ℕ) :
    MulAction (JetAut k X n) (WordJet k X n) where
  smul := run
  one_smul := one_run
  mul_smul := mul_run

def cutPoint (h : n ≤ m) (F : JetAut k X m) : JetAut k X n :=
  ⟨F.val.cut h, F.val.bijective_cut F.property h⟩

theorem cutPoint_run (h : n ≤ m) (F : JetAut k X m) (P : WordJet k X m) :
    (cutPoint h F).run (rest h P) = rest h (F.run P) := (F.val.cut_natural h P).symm

def drop (h : n ≤ m) : JetAut k X m →* JetAut k X n where
  toFun := cutPoint h
  map_one' := by
    apply ext_run
    intro J
    obtain ⟨P,rfl⟩ := rest_surj h J
    rw [cutPoint_run, one_run, one_run]
  map_mul' F G := by
    apply ext_run
    intro J
    obtain ⟨P,rfl⟩ := rest_surj h J
    rw [cutPoint_run, mul_run, mul_run, cutPoint_run, cutPoint_run]

@[simp] theorem drop_run (h : n ≤ m) (F : JetAut k X m) (P : WordJet k X m) :
    (drop h F).run (rest h P) = rest h (F.run P) := cutPoint_run h F P

theorem rest_action (h : n ≤ m) (F : JetAut k X m) (P : WordJet k X m) :
    rest h (F • P) = drop h F • rest h P := (drop_run h F P).symm

@[simp] theorem drop_refl (F : JetAut k X n) : drop (le_refl n) F = F :=
  ext_run _ _ (drop_run (le_refl n) F)

theorem drop_trans {j : ℕ} (h : n ≤ j) (e : j ≤ m) (F : JetAut k X m) :
    drop h (drop e F) = drop (h.trans e) F := by
  apply ext_run
  intro J
  obtain ⟨P,rfl⟩ := rest_surj (h.trans e) J
  calc
    (drop h (drop e F)).run (rest (h.trans e) P) =
        (drop h (drop e F)).run (rest h (rest e P)) := by rw [rest_comp]
    _ = rest h ((drop e F).run (rest e P)) := drop_run h (drop e F) _
    _ = rest h (rest e (F.run P)) := by rw [drop_run]
    _ = rest (h.trans e) (F.run P) := rest_comp h e (F.run P)
    _ = (drop (h.trans e) F).run (rest (h.trans e) P) := (drop_run (h.trans e) F P).symm

end JetAut

/-- The coherent family of group points now realizes the actual
continuous formal automorphism via the previous inverse-limit work. -/
def JetTower.ofAut (A : ∀ n, JetAut k X n)
    (compat : ∀ m n (h : n ≤ m), JetAut.drop h (A m) = A n) :
    JetTower k X (fun _ : X => 1) where
  maps n := Equiv.ofBijective (A n).run (A n).property
  commutes m n h P :=
    (JetAut.drop_run h (A m) P).symm.trans
      (congrArg (fun F : JetAut k X n => F.run (rest h P)) (compat m n h))
  mul n := (A n).val.mul
  add n := (A n).val.add
  scale n := (A n).val.smul
  unit n := (A n).val.one
  aug P := (A 1).val.aug (le_refl 1) P

/-- In particular one needs only adjacent compatibility of the point
group restrictions to meet the stronger inverse-limit interface. -/
def JetTower.ofAutSteps (A : ∀ n, JetAut k X n)
    (compat : ∀ n, JetAut.drop (Nat.le_succ n) (A (n+1)) = A n) :
    JetTower k X (fun _ : X => 1) :=
  JetTower.ofAut A (fun m n h => by
    induction h with
    | refl => exact JetAut.drop_refl _
    | @step j hj ih =>
      rw [← JetAut.drop_trans hj (Nat.le_succ j), compat j, ih])

#print axioms JetAut.pointGroup
#print axioms JetAut.drop
#print axioms JetAut.rest_action
#print axioms JetAut.drop_trans
#print axioms JetTower.ofAut
#print axioms JetTower.ofAutSteps

end HigherReconstruction.Moser.InverseLimit

