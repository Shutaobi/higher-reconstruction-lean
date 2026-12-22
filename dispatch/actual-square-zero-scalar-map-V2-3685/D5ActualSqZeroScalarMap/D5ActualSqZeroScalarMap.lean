import D5ActualMvPolynomialRelativeJet

/-! Both components of a genuine first jet can be read after an
actual scalar ring homomorphism. This is the square-zero map
for equal base and tangent modules, not a map into a product ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

def actualSqZeroScalarMap (f : R →+* S) : TrivSqZeroExt R R →+* TrivSqZeroExt S S where
  toFun d := (f d.fst,f d.snd)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_add' := by
    intro a b
    apply TrivSqZeroExt.ext
    · exact map_add f a.fst b.fst
    · exact map_add f a.snd b.snd
  map_mul' := by
    intro a b
    apply TrivSqZeroExt.ext
    · exact map_mul f a.fst b.fst
    · let a' : TrivSqZeroExt S S := (f a.fst,f a.snd)
      let b' : TrivSqZeroExt S S := (f b.fst,f b.snd)
      change f (a * b).snd = (a' * b').snd
      calc
        _ = f (a.fst * b.snd + b.fst * a.snd) :=
          congrArg f (actualJet_snd_mul (x := a) (y := b))
        _ = a'.fst * b'.snd + b'.fst * a'.snd := by
          change f (a.fst * b.snd + b.fst * a.snd) =
            f a.fst * f b.snd + f b.fst * f a.snd
          simp only [map_add, map_mul]
        _ = _ := (actualJet_snd_mul (x := a') (y := b')).symm

theorem actualSqZeroScalarMap_fst (f : R →+* S) (d : TrivSqZeroExt R R) :
    (actualSqZeroScalarMap f d).fst = f d.fst := rfl
theorem actualSqZeroScalarMap_snd (f : R →+* S) (d : TrivSqZeroExt R R) :
    (actualSqZeroScalarMap f d).snd = f d.snd := rfl

#print axioms actualSqZeroScalarMap
#print axioms actualSqZeroScalarMap_fst
#print axioms actualSqZeroScalarMap_snd
end HigherReconstruction.D5ActualAffine
end
