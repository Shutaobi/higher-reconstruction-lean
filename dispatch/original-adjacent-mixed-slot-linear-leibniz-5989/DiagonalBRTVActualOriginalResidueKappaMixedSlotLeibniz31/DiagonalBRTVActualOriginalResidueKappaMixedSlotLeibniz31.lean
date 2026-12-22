import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkRawTerms31

/-! Native Leibniz read at the one common mixed slot in the
original κ,mixed,right word. Linearity is that of the given
actual cochain at this slot, and not a postulated property of
the scan. No assertion about other positions is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Y Z : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphKappaMixedSlotLeibniz31
    (f : multilinearTerms31 (G) r) (v : Table.Walk (G) (.inl ()) (.inl ()))
    (a : ((G).hom (.inl ()) (.inl ())).X p)
    (b : ((G).hom (.inr Y) (.inl ())).X q)
    (c : ((G).hom (.inr X) (.inr Y)).X t)
    (w : Table.Walk (G) (.inr Z) (.inr X))
    (h : v.deg+(((p+q)+1)-1+(Table.Walk.cons (L:=(G)) c w).deg)+r=n) :
    let W := Table.Walk.cons (L:=(G)) c w
    let z : ((G).hom (.inr Y) (.inl ())).X ((p+q)+1) :=
      ((G).hom (.inr Y) (.inl ())).d (p+q)
        ((G).m (a:=.inr Y) (b:=.inl ()) (c:=.inl ()) rfl a b)
    let l : ((G).hom (.inr Y) (.inl ())).X ((p+q)+1) :=
      (G).m (a:=.inr Y) (b:=.inl ()) (c:=.inl ())
        (show (p+1)+q=(p+q)+1 by omega) (((G).hom (.inl ()) (.inl ())).d p a) b
    let m : ((G).hom (.inr Y) (.inl ())).X ((p+q)+1) :=
      (G).m (a:=.inr Y) (b:=.inl ()) (c:=.inl ())
        (show p+(q+1)=(p+q)+1 by omega) a (((G).hom (.inr Y) (.inl ())).d q b)
    Slot (n:=n) (rawCoeff31 f.val) v W h z =
      Slot (n:=n) (rawCoeff31 f.val) v W h l +
        twist p (Slot (n:=n) (rawCoeff31 f.val) v W h m) := by
  intro W z l m
  have hProd : z = l + twist p m :=
    (G).leibniz (a:=.inr Y) (b:=.inl ()) (c:=.inl ()) rfl a b
  have hf : Multilinear (rawCoeff31 f.val) := f.property
  obtain ⟨Q,hQ⟩ := hf (p:=(p+q)+1) (n:=n) v W h
  calc
    _ = Q z := hQ z
    _ = Q (l+twist p m) := congrArg Q hProd
    _ = Q l + Q (twist p m) := map_add Q l (twist p m)
    _ = Q l + twist p (Q m) :=
      congrArg (fun x : ((G).hom (.inr Z) (.inl ())).X n => Q l+x) (twist_map Q p m)
    _ = _ :=
      congrArg₂ (fun I J : ((G).hom (.inr Z) (.inl ())).X n => I+J)
        (hQ l).symm (congrArg (twist p) (hQ m).symm)

#print axioms originalResidueGraphKappaMixedSlotLeibniz31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
