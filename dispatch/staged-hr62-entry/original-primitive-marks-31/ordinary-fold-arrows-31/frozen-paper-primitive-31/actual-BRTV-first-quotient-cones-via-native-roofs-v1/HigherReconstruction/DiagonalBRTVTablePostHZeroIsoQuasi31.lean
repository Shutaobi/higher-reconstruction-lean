import HigherReconstruction.DiagonalBRTVIdentity
import HigherReconstruction.DiagonalEnhancementAction

/-! An actual degree-zero cycle with an inverse in H⁰ induces a
quasi-isomorphism on every representable Hom by composition in
each grade. No cochain-level inverse to the cycle is assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (cls exacts onH onH_cls onCycles)
open DiagonalTower (Quasi)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y : S}

theorem postH_comp31 (f : L.ZMap X Y 0) (W : S) (n : ℤ) (x : L.Hom W X n) :
    onH (L.post W f) n x = L.comp (zero_add n) (degreeZero f) x := by
  obtain ⟨x,rfl⟩ := (exacts (L.hom W X) n).mkQ_surjective x
  change onH (L.post W f) n (cls (L.hom W X) n x) =
    L.comp (zero_add n) (cls (L.hom X Y) 0 f) (cls (L.hom W X) n x)
  calc
    _ = cls (L.hom W Y) n (onCycles (L.post W f) n x) := onH_cls (L.post W f) x
    _ = cls (L.hom W Y) n (L.zcomp (zero_add n) f x) :=
      congrArg (cls (L.hom W Y) n) (Subtype.ext rfl)
    _ = _ := (L.comp_cls (zero_add n) f x).symm

theorem postQuasi_of_HZeroInvertible31 (f : L.ZMap X Y 0) (h : L.Invertible (degreeZero f))
    (W : S) : Quasi (L.post W f) := by
  obtain ⟨g,hg,hf⟩ := h
  apply quasi_of_bij
  intro n
  let p := degreeZero f
  let q := zero_add n
  let e := zero_add (0:ℤ)
  have hl : Function.LeftInverse (fun x : L.Hom W Y n => L.comp q g x) (onH (L.post W f) n) := by
    intro x
    change L.comp q g (onH (L.post W f) n x) = x
    rw [postH_comp31 f W n,← L.reassocH e q q q g p x,hg]
    exact (unitH x).1
  have hr : Function.RightInverse (fun x : L.Hom W Y n => L.comp q g x) (onH (L.post W f) n) := by
    intro x
    change onH (L.post W f) n (L.comp q g x) = x
    rw [postH_comp31 f W n,← L.reassocH e q q q p g x,hf]
    exact (unitH x).1
  exact ⟨hl.injective,hr.surjective⟩

#print axioms postH_comp31
#print axioms postQuasi_of_HZeroInvertible31
end HigherReconstruction.PointRecovery.Morita.Table
end
