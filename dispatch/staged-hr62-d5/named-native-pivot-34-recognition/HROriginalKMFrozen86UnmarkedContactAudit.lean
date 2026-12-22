import HigherReconstruction.D5QuotientContact
import HigherReconstruction.D5OrdinaryContactFinal
import HigherReconstruction.D5GeoRegularPair

/-! Import-only receipt for the frozen §8.6 / Theorem d5:counterexample
two separation statements. No theorem or assumption is added here. -/
open HigherReconstruction.D5Contact.Formal
open HigherReconstruction.D5Contact.Formal.Geometry
universe u

#check (fun (K : Type u) [Field K] [CharZero K] {c d : K}
    (e : Local.BaseRing c ≃ₐ[K] Local.BaseRing d) =>
  (QuotientContact.distinguish_hypersurface_quotients e : c = d))
#check OrdinaryContactFinal.distinguish_ordinary_22
#print axioms QuotientContact.distinguish_hypersurface_quotients
#print axioms OrdinaryContactFinal.distinguish_ordinary_22
