import HigherReconstruction.HHPeriodLocalization

/-! Reduce the graded Hom comparison to its exact degree-zero part.
The argument uses the supplied degree −n isomorphism on the original
source, the existing typed precomposition naturality, and the two
true unit equations. It does not promote an H⁰ functor to a graded
functor or construct geometric distinguishedness. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.Functor

universe u v w
variable {O : Type v} {U : Type w} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U}

theorem fullyFaithful_of_degreeZero_of_shifts21 (F : Functor C D f) (sh : C.Shifts)
    (h0 : ∀ X Y : O, Function.Bijective (F.atDeg X Y 0)) : F.FullyFaithful := by
  intro X Y n
  obtain ⟨Z,⟨e⟩⟩ := sh X (-n)
  have en : (-n)+n=0 := neg_add_cancel n
  constructor
  · intro a b h
    have hc' : F.atDeg Z Y 0 (C.pre e.grade Y n 0 en a) =
        F.atDeg Z Y 0 (C.pre e.grade Y n 0 en b) := by
      calc
        _ = D.pre (F.grade e.grade) (f Y) n 0 en (F.atDeg X Y n a) :=
          F.pre e.grade Y n 0 en a
        _ = D.pre (F.grade e.grade) (f Y) n 0 en (F.atDeg X Y n b) :=
          congrArg (fun y : D.W (f X) (f Y) n => D.pre (F.grade e.grade) (f Y) n 0 en y) h
        _ = _ := (F.pre e.grade Y n 0 en b).symm
    have hc := (h0 Z Y).injective hc'
    have hp : C.mul e.hom a.val = C.mul e.hom b.val :=
      congrArg (fun z : C.W Z Y 0 => z.val) hc
    exact Subtype.ext (e.cancel hp)
  · intro y
    let yd : D.W (f Z) (f Y) 0 := D.pre (F.grade e.grade) (f Y) n 0 en y
    obtain ⟨z,hz⟩ := (h0 Z Y).surjective yd
    let a : C.W X Y n := C.pre e.cog Y 0 n (by omega) z
    refine ⟨a,Subtype.ext ?_⟩
    change F.map (C.mul e.inv z.val) = y.val
    have hz0 : F.map z.val = D.mul (F.map e.hom) y.val :=
      congrArg (fun w : D.W (f Z) (f Y) 0 => w.val) hz
    have he : D.mul (F.map e.inv) (F.map e.hom) = D.one (f X) := (F.iso e).right
    rw [F.mul,hz0,← D.assoc,he,D.one_mul]

#print axioms fullyFaithful_of_degreeZero_of_shifts21
end HigherReconstruction.Periodic.Cat.Functor
end
