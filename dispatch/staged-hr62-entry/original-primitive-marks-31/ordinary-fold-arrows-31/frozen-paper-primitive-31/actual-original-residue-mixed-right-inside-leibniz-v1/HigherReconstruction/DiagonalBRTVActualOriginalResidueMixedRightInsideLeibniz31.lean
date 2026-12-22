import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkRawTerms31

/-! The actual inside face after folding the mixed/right pair
of the original κ,mixed,right word. The prefix is the original
leading κ letter, and the multiplication is the graph source
action. The Leibniz sign is the degree of the mixed letter. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Y Z : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphMixedRightInsideLeibniz31
    (f : multilinearTerms31 (G) r)
    (a : ((G).hom (.inl ()) (.inl ())).X p)
    (b : ((G).hom (.inr Y) (.inl ())).X q)
    (c : ((G).hom (.inr X) (.inr Y)).X t)
    (w : Table.Walk (G) (.inr Z) (.inr X))
    (h : (Table.Walk.cons (L:=(G)) a (.cons b (.cons c w))).deg+r+2=n) :
    let V : Table.Walk (G) (.inl ()) (.inl ()) :=
      Table.Walk.nil (L:=(G)) (Sum.inl ())
    let A := V.append (.cons a (Table.Walk.nil (L:=(G)) (Sum.inl ())))
    let bc : ((G).hom (.inr X) (.inl ())).X (q+t) :=
      (G).m (a:=.inr X) (b:=.inr Y) (c:=.inl ()) rfl b c
    let x : ((G).hom (.inr X) (.inl ())).X ((q+t)+1) :=
      (G).m (a:=.inr X) (b:=.inr Y) (c:=.inl ())
        (show (q+1)+t=(q+t)+1 by omega) (((G).hom (.inr Y) (.inl ())).d q b) c
    let y : ((G).hom (.inr X) (.inl ())).X ((q+t)+1) :=
      (G).m (a:=.inr X) (b:=.inr Y) (c:=.inl ())
        (show q+(t+1)=(q+t)+1 by omega) b (((G).hom (.inr X) (.inr Y)).d t c)
    let hI : A.deg+((q+t)-1+w.deg)+r+1=n := by
      have h₀ : p-1+(q-1+(t-1+w.deg))+r+2=n := by simpa only [deg_cons] using h
      simp only [A,V,deg_append,deg_cons,deg_nil,zero_add,add_zero]
      omega
    let hS : A.deg+(((q+t)+1)-1+w.deg)+r=n := by omega
    Table.Walk.inside (n:=n) (rawCoeff31 f.val) A bc w hI =
      -twist (A.deg+r)
        (Slot (n:=n) (rawCoeff31 f.val) A w hS x +
          twist q (Slot (n:=n) (rawCoeff31 f.val) A w hS y)) := by
  intro V A bc x y hI hS
  let F : TermsAt (G) r := rawCoeff31 f.val
  let z : ((G).hom (.inr X) (.inl ())).X ((q+t)+1) :=
    ((G).hom (.inr X) (.inl ())).d (q+t) bc
  have hProd : z=x+twist q y :=
    (G).leibniz (a:=.inr X) (b:=.inr Y) (c:=.inl ()) rfl b c
  have hF : Multilinear F := f.property
  obtain ⟨E,hE⟩ := hF (p:=(q+t)+1) (n:=n) A w hS
  have hSlot : Slot F A w hS z = Slot F A w hS x + twist q (Slot F A w hS y) := by
    calc
      _ = E z := hE z
      _ = E (x+twist q y) := congrArg E hProd
      _ = E x + E (twist q y) := map_add E x (twist q y)
      _ = E x + twist q (E y) :=
        congrArg (fun u₀ : ((G).hom (.inr Z) (.inl ())).X n => E x+u₀) (twist_map E q y)
      _ = _ := congrArg₂ (fun I J : ((G).hom (.inr Z) (.inl ())).X n => I+J)
        (hE x).symm (congrArg (twist q) (hE y).symm)
  have hRead : Table.Walk.inside (n:=n) F A bc w hI = -twist (A.deg+r) (Slot F A w hS z) := rfl
  exact hRead.trans (congrArg (fun u₀ : ((G).hom (.inr Z) (.inl ())).X n => -twist (A.deg+r) u₀) hSlot)

#print axioms originalResidueGraphMixedRightInsideLeibniz31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
