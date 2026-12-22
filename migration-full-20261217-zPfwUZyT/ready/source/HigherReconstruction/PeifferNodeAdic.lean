import HigherReconstruction.PeifferNodeLimit

/-! # Scalar-compatible bijection from the actual Mathlib adic completion
No auxiliary ring structure on the completion is used in this file.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open PowerSeries
universe u
variable {k : Type u} [Field k]
open AdicCompletion

theorem assemble_add (f g : Seq k) :
    assemble (f+g) = assemble f + assemble g := by
  apply required
  intro n
  change Below n (incl k (f n + g n)) ((assemble f).val + (assemble g).val)
  rw [map_add]
  exact (at_limit f n).add (at_limit g n)

theorem assemble_scale (c : cone k) (f : Seq k) :
    assemble (c • f) = scalar k c * assemble f := by
  apply required
  intro n
  change Below n (incl k (c * f n)) (incl k c * (assemble f).val)
  rw [map_mul]
  exact Below.mul (fun _ _ => rfl) (at_limit f n)

def limitSeries (x : Complete k) : Formal k :=
  assemble (Classical.choose (mk_surjective (origin k) (cone k) x))

theorem limit_mk (f : Seq k) :
    limitSeries (AdicCompletion.mk (origin k) (cone k) f) = assemble f :=
  (same _ f).mp (Classical.choose_spec (mk_surjective (origin k) (cone k) _))

def glue (k : Type u) [Field k] :
    Complete k →ₛₗ[(scalar k).toRingHom] Formal k where
  toFun := limitSeries
  map_add' x y := by
    obtain ⟨f,rfl⟩ := mk_surjective (origin k) (cone k) x
    obtain ⟨g,rfl⟩ := mk_surjective (origin k) (cone k) y
    rw [←map_add,limit_mk,limit_mk,limit_mk,assemble_add]
  map_smul' c x := by
    obtain ⟨f,rfl⟩ := mk_surjective (origin k) (cone k) x
    rw [←map_smul,limit_mk,limit_mk]
    exact assemble_scale c f

theorem glue_mk (f : Seq k) :
    glue k (AdicCompletion.mk (origin k) (cone k) f) = assemble f := limit_mk f

theorem glue_bijective [NeZero (2:k)] : Function.Bijective (glue k) := by
  constructor
  · intro x y h
    obtain ⟨f,rfl⟩ := mk_surjective (origin k) (cone k) x
    obtain ⟨g,rfl⟩ := mk_surjective (origin k) (cone k) y
    rw [glue_mk,glue_mk] at h
    exact (same _ _).mpr h
  · intro x
    obtain ⟨f,rfl⟩ := realizes x
    exact ⟨_,glue_mk f⟩

theorem glue_of (c : cone k) : glue k (AdicCompletion.of (origin k) (cone k) c) = scalar k c := by
  let f : Seq k := ⟨fun _ => c,fun _ => rfl⟩
  change glue k (AdicCompletion.mk (origin k) (cone k) f) = scalar k c
  rw [glue_mk]
  exact required _ _ (fun _ _ _ => rfl)

#print axioms glue_of
#print axioms glue_bijective
end HigherReconstruction.ResidueDual.Node.Cech

