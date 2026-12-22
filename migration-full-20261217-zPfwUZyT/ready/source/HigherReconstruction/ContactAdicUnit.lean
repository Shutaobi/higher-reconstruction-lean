import HigherReconstruction.ContactAdicTower

/-! Coherent units on actual quotients lift to a unit, and compatible
contact equations lift as literal equalities. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.Adic

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
variable {I : Ideal A} [IsAdicComplete I A]

def CoherentUnits (u : ∀ n, (Quot I n)ˣ) : Prop :=
  ∀ m n (h : m ≤ n),
    Units.map (drop (k:=k) I h).toMonoidHom (u n) = u m

omit [IsAdicComplete I A] in
theorem coherent_unit_vals (u : ∀ n, (Quot I n)ˣ)
    (h : CoherentUnits (k:=k) u) :
    Coherent (k:=k) I (fun n => (u n).val) :=
  fun m n a => congrArg Units.val (h m n a)

omit [IsAdicComplete I A] in
theorem coherent_inv_vals (u : ∀ n, (Quot I n)ˣ)
    (h : CoherentUnits (k:=k) u) :
    Coherent (k:=k) I (fun n => ((u n)⁻¹).val) := by
  intro m n a
  exact congrArg (fun w : (Quot I m)ˣ => (w⁻¹).val) (h m n a)

def liftUnits (u : ∀ n, (Quot I n)ˣ) (h : CoherentUnits (k:=k) u) : Aˣ where
  val := lift I _ (coherent_unit_vals u h)
  inv := lift I _ (coherent_inv_vals u h)
  val_inv := cut_separates (k:=k) I (by intro n; simp)
  inv_val := cut_separates (k:=k) I (by intro n; simp)

@[simp] theorem cut_liftUnits (u : ∀ n, (Quot I n)ˣ)
    (h : CoherentUnits (k:=k) u) (n : ℕ) :
    cut (k:=k) I n (liftUnits u h).val = (u n).val :=
  cut_lift I _ (coherent_unit_vals u h) n

theorem compatible_contact (T : Tower (k:=k) I)
    (u : ∀ n, (Quot I n)ˣ) (h : CoherentUnits (k:=k) u) (x y : A)
    (eq : ∀ n, T.levels n (cut (k:=k) I n x) * (u n).val = cut (k:=k) I n y) :
    T.assemble x * (liftUnits u h).val = y := by
  apply cut_separates (k:=k) I
  intro n
  rw [map_mul, T.assemble_spec, cut_liftUnits]
  exact eq n

#print axioms liftUnits
#print axioms compatible_contact
end HigherReconstruction.ContactFormal.Adic
