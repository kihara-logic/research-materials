module

public import HFSplit.Detection

@[expose] public section

/-!
# Agreement with a partial prediction (Proposition 11)

`Recurrent d n` means the type of n reappears beyond every bound. Finitely
many root codes ensure one such type by a finite maximum argument.
`Exact q n v` says a stage attains v refinements and no stage has more.
A predictor must be correct whenever it halts. `matchCount` allows the
prediction to be made at an earlier position j of the same type. Pair j
with a time bound in `match_re`, so divergence on one input cannot block
a successful prediction on another.
-/
/-! The stronger partial-prediction statement in Section 5. -/
namespace HFSplit
open Primrec Nat.Partrec Nat.Partrec.Code

def Recurrent (d n : ℕ) := ∀ t, ∃ s > t, typ d n = typ d s

theorem recurrent_exists (d) : ∃ n, 0 < n ∧ Recurrent d n := by
  classical
  have h : ∃ v : Fin (cap d), ∀ t, ∃ s > t, typ d s = v.val := by
    by_contra! h'
    choose b hb using h'
    let t := Finset.univ.sup b + 1
    let v : Fin (cap d) := ⟨typ d t,typ_lt _ _⟩
    exact hb v t (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v))) rfl
  obtain ⟨v,hv⟩ := h
  obtain ⟨n,hn,he⟩ := hv 0
  refine ⟨n,hn,fun t => ?_⟩
  obtain ⟨s,hs,h⟩ := hv t
  exact ⟨s,hs,he.trans h.symm⟩

/-- The eventual cardinality is attained and bounds every earlier count. -/
def Exact (q n v : ℕ) :=
  (∃ t, (refs t q n).card = v) ∧ ∀ t, (refs t q n).card ≤ v

theorem exact_exists (q n) : ∃ v, Exact q n v := by
  obtain ⟨s,h⟩ := stabilize (2*q+1)
  refine ⟨_,⟨s,rfl⟩,?_⟩
  intro t
  rcases le_total t s with ht|ht
  · exact Finset.card_le_card (refs_mono ht _ _)
  · exact le_of_eq (congrArg Finset.card (low ht (h t ht) le_rfl n).symm)

def predicts (c : Code) := ∀ q n v, 0 < q → 0 < n →
  v ∈ eval c (Encodable.encode (q,n)) → Exact q n v

def matchCount (c : Code) (p : ℕ × ℕ) :=
  ∃ j, 0 < j ∧ j ≤ p.2 ∧ typ (2*p.1) j = typ (2*p.1) p.2 ∧
    (refs p.2 p.1 p.2).card ∈ eval c (Encodable.encode (p.1,j))

theorem match_re (c : Code) : REPred (matchCount c) := by
  let W (p : ℕ × ℕ) (z : ℕ) := 0 < z.unpair.1 ∧ z.unpair.1 ≤ p.2 ∧
    typ (2*p.1) z.unpair.1 = typ (2*p.1) p.2 ∧
    evaln z.unpair.2 c (Encodable.encode (p.1,z.unpair.1)) = some (refs p.2 p.1 p.2).card
  have hw : PrimrecRel W := by
    have q : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.1 := fst.comp fst
    have i : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.2 := snd.comp fst
    have j : Primrec fun p : (ℕ × ℕ) × ℕ => p.2.unpair.1 := fst.comp (unpair.comp snd)
    have d := nat_mul.comp (Primrec.const 2) q
    apply (nat_lt.comp (Primrec.const 0) j).and
    apply (nat_le.comp j i).and
    apply (Primrec.eq.comp (prTyp.comp d j) (prTyp.comp d i)).and
    have cnt := prRefs.comp (Primrec.pair i (Primrec.pair q i))
    have hh := Primrec.eq.comp
      (primrec_evaln.comp (Primrec.pair
        (Primrec.pair (snd.comp (unpair.comp snd)) (Primrec.const c))
        (Primrec.encode.comp (Primrec.pair q j))))
      (option_some.comp cnt)
    exact hh.of_eq (fun _ => Iff.rfl)
  apply (reExists hw).of_eq
  intro p
  constructor
  · rintro ⟨z,hj,hi,he,hv⟩
    exact ⟨_,hj,hi,he,evaln_sound hv⟩
  · rintro ⟨j,hj,hi,he,hv⟩
    obtain ⟨k,hk⟩ := evaln_complete.mp hv
    refine ⟨Nat.pair j k,?_⟩
    simp only [W,Nat.unpair_pair]
    exact ⟨hj,hi,he,hk⟩

theorem refs_congr {q i j} (h : typ (2*q) i = typ (2*q) j) (t) :
    refs t q i = refs t q j := by
  ext v
  simp only [mem_refs,h]

end HFSplit
