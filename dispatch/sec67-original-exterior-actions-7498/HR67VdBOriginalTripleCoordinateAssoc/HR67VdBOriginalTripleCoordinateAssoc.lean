import HigherReconstruction.HR67VdBOriginalLengthCutAt
import HigherReconstruction.HR67GZVertexBalancedOuter

/-! The two associations of actual endpoint-matched original words
index the same coefficient arrays. The additive reindex preserves
the two exterior actions separately, not the different middle actions.
There is no identification of tensor carriers here. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {I J : Type u} (q : GradedQuiver I J) (n m r : ℕ)

abbrev VdBOriginalTripleJunctionLeft :=
  MatchingEndpointPair
    (fun p : VdBOriginalLengthJunction q n m => originalWordFinish q m p.val.2)
    (originalWordStart q r)

abbrev VdBOriginalTripleJunctionRight :=
  MatchingEndpointPair (originalWordFinish q n)
    (fun p : VdBOriginalLengthJunction q m r => originalWordStart q m p.val.1)

local notation "JL" => VdBOriginalTripleJunctionLeft q n m r
local notation "JR" => VdBOriginalTripleJunctionRight q n m r

/-- Reassociate the same ordered three paths and the two genuine original
incidence proofs, without reference to a product of tensors. -/
def vdBOriginalTripleJunctionAssoc : JL ≃ JR where
  toFun p := ⟨(p.val.1.val.1, ⟨(p.val.1.val.2, p.val.2), p.property⟩), p.val.1.property⟩
  invFun p := ⟨(⟨(p.val.1, p.val.2.val.1), p.property⟩, p.val.2.val.2), p.val.2.property⟩
  left_inv := by
    rintro ⟨⟨⟨⟨a, b⟩, hab⟩, c⟩, hbc⟩
    rfl
  right_inv := by
    rintro ⟨⟨a, ⟨⟨b, c⟩, hbc⟩⟩, hab⟩
    rfl

variable {k : Type u} [Field k]

def vdBOriginalTripleCoordinateAssoc : (JL → k) ≃+ (JR → k) where
  toFun f p := f ((vdBOriginalTripleJunctionAssoc q n m r).symm p)
  invFun g p := g (vdBOriginalTripleJunctionAssoc q n m r p)
  left_inv f := funext fun p => congrArg f ((vdBOriginalTripleJunctionAssoc q n m r).symm_apply_apply p)
  right_inv g := funext fun p => congrArg g ((vdBOriginalTripleJunctionAssoc q n m r).apply_symm_apply p)
  map_add' _ _ := rfl

local notation "ML" => matchingEndpointLabel
  (fun p : VdBOriginalLengthJunction q n m => originalWordFinish q m (Prod.snd (Subtype.val p)))
  (originalWordStart q r)
local notation "MR" => matchingEndpointLabel (originalWordFinish q n)
  (fun p : VdBOriginalLengthJunction q m r => originalWordStart q m (Prod.fst (Subtype.val p)))
local notation "SL" =>
  (fun p : JL => originalWordStart q n (Prod.fst (Subtype.val (Prod.fst (Subtype.val p)))))
local notation "SR" => (fun p : JR => originalWordStart q n (Prod.fst (Subtype.val p)))
local notation "TL" => (fun p : JL => originalWordFinish q r (Prod.snd (Subtype.val p)))
local notation "TR" =>
  (fun p : JR => originalWordFinish q r (Prod.snd (Subtype.val (Prod.snd (Subtype.val p)))))

theorem vdBOriginalTripleCoordinateAssoc_reads (s : I → k) (x : JL → k) (p : JL) :
    let e := vdBOriginalTripleJunctionAssoc q n m r
    let E := vdBOriginalTripleCoordinateAssoc (k:=k) q n m r
    letI : Module (I → k) (JL → k) := endpointModule (k:=k) ML
    letI : Module (I → k) (JR → k) := endpointModule (k:=k) MR
    E x (e p) = x p ∧
      E (endpointOuterScale ML SL s x) = endpointOuterScale MR SR s (E x) ∧
      E (endpointOuterScale ML TL s x) = endpointOuterScale MR TR s (E x) := by
  let e := vdBOriginalTripleJunctionAssoc q n m r
  let E := vdBOriginalTripleCoordinateAssoc (k:=k) q n m r
  letI : Module (I → k) (JL → k) := endpointModule (k:=k) ML
  letI : Module (I → k) (JR → k) := endpointModule (k:=k) MR
  change E x (e p) = x p ∧
    E (endpointOuterScale ML SL s x) = endpointOuterScale MR SR s (E x) ∧
    E (endpointOuterScale ML TL s x) = endpointOuterScale MR TR s (E x)
  refine ⟨congrArg x (e.symm_apply_apply p), ?_, ?_⟩
  · funext a
    change endpointOuterScale ML SL s x (e.symm a) = endpointOuterScale MR SR s (E x) a
    calc
      _ = s (SL (e.symm a)) * x (e.symm a) := endpointOuterScale_apply ML SL s x (e.symm a)
      _ = s (SR a) * E x a := rfl
      _ = _ := (endpointOuterScale_apply MR SR s (E x) a).symm
  · funext a
    change endpointOuterScale ML TL s x (e.symm a) = endpointOuterScale MR TR s (E x) a
    calc
      _ = s (TL (e.symm a)) * x (e.symm a) := endpointOuterScale_apply ML TL s x (e.symm a)
      _ = s (TR a) * E x a := rfl
      _ = _ := (endpointOuterScale_apply MR TR s (E x) a).symm

#print axioms vdBOriginalTripleJunctionAssoc
#print axioms vdBOriginalTripleCoordinateAssoc
#print axioms vdBOriginalTripleCoordinateAssoc_reads
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
