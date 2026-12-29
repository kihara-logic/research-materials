module

public import V14.Jensen
public import V14.Depth

@[expose] public section

/-!
# Detecting agreement and obtaining a predictor from a decider

The condition in `matchCount` is c.e. uniformly in (q,i) for a fixed
predictor. `matchStage_all` represents it without an oracle. A fixed true
witness fits at every sufficiently late stage. Conversely each successful
test yields genuine agreement and i < H_t. Thus the argument of
V14/Recurrence.lean applies with the indexed version of Lemma 6.

`predictor` searches for the first negative answer at k = j+1. Its result
j is the final count. The contradiction is assembled in V14.lean using
`proposition11_paper`. The last section here also retains the original
initial-segment version of the upper bound for comparison.
-/
namespace V14Audit
open HFSplit Classical Nat.Partrec Nat.Partrec.Code
noncomputable section
set_option maxHeartbeats 1300000

/- The search in §5 has no oracle atom. The tautological equality
    records the free occurrence of i regardless of the chosen Σ₁ definition. -/
open V14Comparison in
theorem matchStage_all (a : Code) : ∃ p : BF 3, freeOfOracle p ∧ occursAt p 1 ∧
    ∀ q i, (matchCount a (q,i) → ∃ b, ∀ t ≥ b, i ≤ t ∧ J2 (n := 1) p q i t) ∧
      ∀ t, J2 (n := 1) p q i t → i < t/16 ∧ matchCount a (q,i) := by
  -- For j ≤ i dovetail all computations of a(q,j) whose 2q-type
  -- matches i. Test the reported value against the count through i.
  obtain ⟨p,hp⟩ := HF14.numerical (match_re a)
  refine ⟨.conj (.eq 1 1) p.erase,⟨trivial,erase_free _⟩,.inl (.inl rfl),fun q i => ?_⟩
  rw [hp q i empty]
  constructor
  · rintro ⟨b,hb⟩
    -- b codes an arbitrary HF object, whereas q and i are ordinals.
    refine ⟨64 + 16*(q+i+b),fun t ht => ?_⟩
    have hv : ∀ j, env2 q i ![b] j < level (t/16) := by
      intro j;fin_cases j
      · exact ord_lt (by omega : q < t/16)
      · exact ord_lt (by omega : i < t/16)
      · exact lt_of_lt_of_le (by omega : b < t/16) (level_strict.id_le _)
    have he : env2 q i ![b] = ![ord q,ord i,b] := by funext j;fin_cases j <;> rfl
    refine ⟨by omega,by omega,![b],hv,rfl,(p.erased _ _).mpr ?_⟩
    rwa [he]
  · rintro t ⟨_,w,hw,_,h⟩
    have he : env2 q i w = ![ord q,ord i,w 0] := by funext j;fin_cases j <;> rfl
    rw [he,p.erased] at h
    exact ⟨ord_mem.mp (hw (Fin.succ 0)),_,h⟩

theorem matchStage (a : Code) : ∃ p : BF 3, ∀ q i,
    matchCount a (q,i) ↔ ∃ t, i ≤ t ∧ J2 (n := 1) p q i t := by
  obtain ⟨p,_,_,hp⟩ := matchStage_all a
  refine ⟨p,fun q i => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨b,hb⟩ := (hp q i).1 h
    exact ⟨b,hb b le_rfl⟩
  · rintro ⟨t,_,ht⟩
    exact ((hp q i).2 t ht).2

theorem proposition11 {a : Code} (h : predicts a) :
    ∃ c, ∀ q ≥ c, ∀ n, 0 < n → Recurrent (2*q) n →
      ¬(eval a (Encodable.encode (q,n))).Dom := by
  -- The second clause of uniform_constants is for (q,i,w). Build p
  -- from a alone. This fixes c before q, the recurrent type and n.
  obtain ⟨_,_,_,_,h6⟩ := DepthComparison.uniform_constants
  obtain ⟨p,hp⟩ := matchStage a
  exact ⟨_,proposition11_of_detection h (h6 1 p) (fun q i _ _ => hp q i)⟩

/-- The first negative answer at k+1 gives the exact final count k. -/
theorem predictor (hc : ComputablePred Split) :
    ∃ a : Code, predicts a ∧ ∀ q n : ℕ, (eval a (Encodable.encode (q,n))).Dom := by
  let R (p : ℕ × ℕ) (j : ℕ) := ¬Split (query p.1 p.2 (j+1))
  have pr : Primrec fun p : (ℕ × ℕ) × ℕ => query p.1.1 p.1.2 (p.2+1) := by
    open Primrec in
      exact Primrec₂.natPair.comp (nat_sub.comp (fst.comp fst) (const 1))
        (Primrec₂.natPair.comp (nat_sub.comp (snd.comp fst) (const 1))
          (nat_sub.comp (succ.comp snd) (const 1)))
  have hr : ComputablePred (fun p : (ℕ × ℕ) × ℕ => R p.1 p.2) :=
    (hc.not.decide.comp pr.to_comp).computablePred
  have ex (p) : ∃ j, R p j := by
    obtain ⟨v,_,hv⟩ := exact_exists (Q (query p.1 p.2 1)) (N (query p.1 p.2 1))
    refine ⟨v,?_⟩
    simp only [R,Split,stage,query,Q,N,K,Nat.unpair_pair,Nat.add_sub_cancel,
      not_exists,not_le,Nat.lt_succ_iff] at hv ⊢
    exact hv
  let f (p) := Nat.find (ex p)
  have hf : Computable f := Computable.find hr ex
  have hcode : Nat.Partrec (fun n => Part.some (f (Denumerable.ofNat (ℕ × ℕ) n))) :=
    Partrec.nat_iff.mp (hf.comp (Computable.ofNat _)).partrec
  obtain ⟨a,ha⟩ := exists_code.mp hcode
  have he (p : ℕ × ℕ) : eval a (Encodable.encode p) = Part.some (f p) := by
    rw [ha];simp only [Denumerable.ofNat_encode]
  refine ⟨a,?_,fun q n => by rw [he];trivial⟩
  intro q n v hq hn hv
  rw [he,Part.mem_some_iff] at hv
  subst v
  have neg (j) : R (q,n) j ↔ (V14Comparison.refSet q n).card ≤ j := by
    simp only [R,V14Comparison.split_card hq hn (Nat.succ_pos j),not_le,Nat.lt_succ_iff]
  apply (V14Comparison.exact_iff q n _).mpr
  exact le_antisymm ((neg _).mp (Nat.find_spec (ex (q,n))))
    (Nat.find_min' (ex (q,n)) ((neg _).mpr le_rfl))

theorem noncomputable14 : ¬ComputablePred Split := by
  intro h
  obtain ⟨a,ha,ht⟩ := predictor h
  obtain ⟨c,hc⟩ := proposition11 ha
  obtain ⟨n,hn,hr⟩ := recurrent_exists (2*c)
  exact hc _ le_rfl n hn hr (ht c n)

theorem approximation :
    ∃ p : BF 3, ∃ c, PrimrecRel (J (semantic (n := 2) p)) ∧
      (∀ A e, Jump A e ↔ ∃ w : Fin 2 → ℕ, p.sat (fun _ => True) A (env e w)) ∧
      (∀ e t, Paper.count (drop (semantic p) e) t ≤ Paper.g c e) ∧
      (∀ e t, Paper.count (change (semantic p) e) t ≤ Paper.limit c e) ∧
      (∀ e, ∃ b, ∀ t ≥ b, J (semantic p) e t ↔ Jump Split e) := by
  obtain ⟨p,hp⟩ := HF14.equation7
  obtain ⟨L⟩ := library
  have h6 := L.lemma6a p
  refine ⟨p,L.c1 p,prJ p,hp,injury_bound h6,change_bound h6,?_⟩
  intro e
  obtain ⟨b,hb⟩ := convergence h6 e
  exact ⟨b,fun t ht => (hb t ht).trans (hp Split e).symm⟩

theorem proposition8 : TruthTable (Jump Split) Halt ∧ ¬Turing Halt Split := by
  obtain ⟨p,hp⟩ := HF14.equation7
  obtain ⟨L⟩ := library
  exact upper p (L.inspect1 p) (prJ p) hp

theorem theorem2 :
    REPred Split ∧ Strict empty Split ∧ Strict Split Halt ∧ TruthTable (Jump Split) Halt :=
  ⟨split_ce,⟨empty_le _,fun h => noncomputable14 (le_empty h)⟩,
   ⟨re_le_halt split_ce,proposition8.2⟩,proposition8.1⟩

theorem theorem2_mathlib :
    REPred Split ∧ degree empty < degree Split ∧ degree Split < degree Halt ∧
    TruthTable (Jump Split) Halt :=
  ⟨theorem2.1,strict_iff.mp theorem2.2.1,strict_iff.mp theorem2.2.2.1,theorem2.2.2.2⟩

end
end V14Audit
