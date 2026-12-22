import HigherReconstruction.D5GeoCechMarkedSpecialize

/-! A genuinely free diagonal column of the same marked algebra
remains free, on its literal reduced unit, through the exact cut. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R S Γ Δ : Type u} [CommRing R] [CommRing S]
  [Ring Γ] [Algebra R Γ] [Ring Δ] [Algebra S Δ]

def fixedDiagonalUnit (e : Γ) (he : e * e = e) : fixed (R := R) e e :=
  ⟨e, (mem_fixed e e e).mpr (by
    calc
      e * e * e = e * e := congrArg (fun x : Γ => x * e) he
      _ = e := he)⟩

theorem MarkedSpecialization.transfer_free_fixedGenerator
    {f : FibreMap R S} (p : MarkedSpecialization (Γ := Γ) (Δ := Δ) f)
    (e : Γ) (he : e * e = e) (v : fixed (R := R) e e)
    (v' : fixed (R := S) (p.red e) (p.red e))
    (read : p.columnMap e e v = v')
    (oldFree : Function.Bijective (fun r : R => r • v)) :
    Function.Bijective (fun s : S => s • v') := by
  have scalar (r : R) : p.columnMap e e (r • v) = f.q r • v' := by
    rw [← read]
    apply Subtype.ext
    change p.red (r • v.val) = f.q r • p.red v.val
    rw [Algebra.smul_def, map_mul, p.scalars, Algebra.smul_def]
  constructor
  · have null (s : S) (hs : s • v' = 0) : s = 0 := by
      obtain ⟨r, rfl⟩ := f.onto s
      obtain ⟨x, hx⟩ := (p.column_kernel e e he he (r • v)).mp ((scalar r).trans hs)
      obtain ⟨y, rfl⟩ := oldFree.2 x
      apply (f.ker r).mpr
      refine ⟨y, oldFree.1 ?_⟩
      exact (mul_smul f.t y v).trans hx
    intro s t h
    apply sub_eq_zero.mp
    apply null
    apply Subtype.ext
    change (s - t) • (v'.val : Δ) = 0
    have hv : s • (v'.val : Δ) = t • (v'.val : Δ) :=
      congrArg (fun w : fixed (R := S) (p.red e) (p.red e) => w.val) h
    calc
      _ = s • (v'.val : Δ) - t • (v'.val : Δ) := sub_smul s t v'.val
      _ = 0 := sub_eq_zero.mpr hv
  · intro z
    obtain ⟨x, hx⟩ := p.column_onto e e he he z
    obtain ⟨r, rfl⟩ := oldFree.2 x
    exact ⟨f.q r, (scalar r).symm.trans hx⟩

theorem MarkedSpecialization.transfer_free_fixedDiagonalUnit
    {f : FibreMap R S} (p : MarkedSpecialization (Γ := Γ) (Δ := Δ) f)
    (e : Γ) (he : e * e = e) (he' : p.red e * p.red e = p.red e)
    (oldFree : Function.Bijective (fun r : R => r • fixedDiagonalUnit (R := R) e he)) :
    Function.Bijective (fun s : S => s • fixedDiagonalUnit (R := S) (p.red e) he') :=
  p.transfer_free_fixedGenerator e he _ _ (Subtype.ext rfl) oldFree

#print axioms fixedDiagonalUnit
#print axioms MarkedSpecialization.transfer_free_fixedGenerator
#print axioms MarkedSpecialization.transfer_free_fixedDiagonalUnit
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
end
