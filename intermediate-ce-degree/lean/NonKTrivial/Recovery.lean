module
public import NonKTrivial.StringLemma
public import HFSplit.Theories
@[expose] public section
namespace NK
open HFSplit Primrec
noncomputable section
open Classical
set_option maxHeartbeats 200000

open V14Comparison
/-!
# Proposition 13. Encoding the problem in the length
For fixed q,x the largest query is the last one since pairing is
increasing in its right argument. The odd factor makes the exponent
of two unambiguous. Unbounded searches below use a certificate and
a primitive recursive check. Their termination is needed only on
the data selected in the proof.
-/
def ceilingQ (q : ℕ) := cap (2*q+1)
def extent (q x : ℕ) := query q x (ceilingQ q) + 1
def width (q x : ℕ) := 2^(Nat.pair q x) * (2*extent q x+1)
theorem prQuery {α : Type} [Primcodable α] {q x k : α → ℕ}
    (a : Primrec q) (b : Primrec x) (c : Primrec k) : Primrec fun w => query (q w) (x w) (k w) :=
  Primrec₂.natPair.comp (nat_sub.comp a (const 1))
    (Primrec₂.natPair.comp (nat_sub.comp b (const 1)) (nat_sub.comp c (const 1)))
theorem prCeiling : Primrec ceilingQ := prCap.comp (succ.comp (nat_mul.comp (const 2) .id))
theorem prWidth : Primrec₂ width := by
  have a : Primrec fun w : ℕ × ℕ => extent w.1 w.2 :=
    succ.comp (prQuery fst snd (prCeiling.comp fst))
  exact nat_mul.comp (prPow.comp (Primrec₂.natPair.comp fst snd))
    (succ.comp (nat_mul.comp (const 2) a))

theorem fits {q k} (x) (h : k ≤ ceilingQ q) : query q x k < width q x := by
  have mono (a) : Monotone (Nat.pair a) := StrictMono.monotone fun _ _ lt => Nat.pair_lt_pair_right a lt
  have le : query q x k ≤ query q x (ceilingQ q) :=
    mono _ (mono _ (Nat.sub_le_sub_right h _))
  have := Nat.mul_le_mul_right (2*extent q x+1) (Nat.two_pow_pos (Nat.pair q x))
  simp only [Nat.succ_eq_add_one,Nat.zero_add,one_mul] at this
  unfold width
  unfold extent at this ⊢
  omega

theorem factor {a b h k : ℕ} (e : 2^a*(2*h+1) = 2^b*(2*k+1)) : a=b := by
  have aux {x y i j : ℕ} (he : 2^x*(2*i+1) = 2^y*(2*j+1)) (lt : x < y) : False := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le lt
    rw [hl,pow_add,pow_succ,Nat.mul_assoc,Nat.mul_assoc] at he
    have := Nat.mul_left_cancel (Nat.two_pow_pos x) he
    omega
  exact le_antisymm (le_of_not_gt (aux e.symm)) (le_of_not_gt (aux e))
theorem width_inj {q x r y} (e : width q x = width r y) : q = r ∧ x = y :=
  Nat.pair_eq_pair.mp (factor e)

-- Give the decoder the pair (q,j), where j is an index and not the
-- possibly very large first representative. Enumerate to its first hit.
def indexOK (a x : ℕ) := New a.unpair.1 x ∧ cnt a.unpair.1 (x-1) = a.unpair.2
theorem prIndex : PrimrecRel indexOK := by
  have q : Primrec fun w : ℕ × ℕ => w.1.unpair.1 := fst.comp (unpair.comp fst)
  have j := prCnt.comp q (nat_sub.comp snd (const 1))
  exact (nat_lt.comp j (prCnt.comp q snd)).and (Primrec.eq.comp j (snd.comp (unpair.comp fst)))
theorem index_det (a x y) (hx : indexOK a x) (hy : indexOK a y) : x=y := by
  have h := (index_iff hx.1 y).mp (hx.2.trans_lt (hy.2.symm.trans_lt hy.1))
  have k := (index_iff hy.1 x).mp (hy.2.trans_lt (hx.2.symm.trans_lt hx.1))
  omega

-- Pair q and j before applying one self-delimiting code. The pairing
-- has rank below (N_q+1)^2, so length is at most twice log₂(N_q+1)
-- plus two before the header. This gives a uniform coefficient four.
theorem smallWidth {U} (h : Optimal U) : ∃ c, ∀ q x, New q x →
    complexity h (width q x) ≤ 4 * len (number q) + c := by
  obtain ⟨c,hc⟩ := describe h (f := fun a x => width a.unpair.1 x)
    (prWidth.comp₂ (fst.comp₂ (unpair.comp₂ .left)) .right) prIndex
    (fun a x y hx hy => by rw [index_det a x y hx hy])
  refine ⟨5+c,fun q x hx => ?_⟩
  let j := cnt q (x-1)
  have hj : j < number q := lt_of_lt_of_le hx (boundCnt q x)
  have hm : max q j ≤ number q := max_le (lower _) hj.le
  obtain ⟨p,t,hp,hl⟩ := hc (Nat.pair q j) x (by simp [indexOK,hx,j])
  rw [Nat.unpair_pair] at hp
  have l : len (Nat.pair q j) ≤ 2*(len (number q)+1) := by
    have a := Nat.pair_lt_max_add_one_sq q j
    have b := Nat.pow_le_pow_left ((Nat.succ_le_succ hm).trans (len_hi (number q)).le) 2
    rw [← pow_mul,Nat.mul_comm _ 2] at b
    exact (Nat.log_mono_right (Nat.le_trans a b)).trans (Nat.log_pow (by decide : 1 < 2) _).le
  exact (upper h hp).trans (by omega)

-- Read the bit at index i from a big-endian string, skipping its sentinel.
def answer (y i : ℕ) := digit y i = true
theorem answer_initial {m i} (h : i < m) :
    answer (initial Split m) i ↔ Split i := by
  unfold answer digit
  rw [initial_len]
  let f := fun j => decide (Split (m-1-j))
  have e : initial Split m + 1 = 2^m + pack f m := by
    change 2^m-1+pack f m+1 = _
    have := Nat.two_pow_pos m
    omega
  rw [e,Nat.testBit_two_pow_add_gt (by omega : m-1-i < m),bit_pack (by omega : m-1-i < m)]
  simp [f,show m-1-(m-1-i)=i by omega]

-- The answers form an initial segment of the positive k. Its last
-- affirmative index is exactly the number of affirmative answers.
def readCount (y q x : ℕ) := Nat.findGreatest
  (fun k => k = 0 ∨ answer y (query q x k)) (ceilingQ q)
theorem prRead : Primrec fun w : ℕ × ℕ × ℕ => readCount w.1 w.2.1 w.2.2 := by
  apply nat_findGreatest (p := fun w k => k=0 ∨ answer w.1 (query w.2.1 w.2.2 k))
    (prCeiling.comp (fst.comp snd))
  exact (Primrec.eq.comp snd (const 0)).or (Primrec.eq.comp
    (prDigit.comp (fst.comp fst)
      (prQuery (fst.comp (snd.comp fst)) (snd.comp (snd.comp fst)) snd)) (const true))
theorem read_correct {q x} (hq : 0 < q) (hx : 0 < x) :
    readCount (initial Split (width q x)) q x = (refSet q x).card := by
  let y := initial Split (width q x)
  let P := fun k => k=0 ∨ answer y (query q x k)
  have hc : (refSet q x).card ≤ ceilingQ q := by
    rw [refSet_card]
    exact (Finset.card_filter_le ..).trans (Finset.card_range _).le
  have he (k) (hk : k ≤ ceilingQ q) : P k ↔ k ≤ (refSet q x).card := by
    by_cases h : k=0
    · simp [P,h]
    · unfold P y;rw [answer_initial (fits x hk),split_card hq hx (Nat.pos_of_ne_zero h)]
      simp [h]
  have good := (he _ hc).mpr le_rfl
  exact le_antisymm ((he _ (Nat.findGreatest_le (P:=P) _)).mp
    (Nat.findGreatest_spec (P:=P) hc good)) (Nat.le_findGreatest (P:=P) hc good)


-- Certificate r pairs a=(q,x) with the positive stopping position v.
-- Width determines a, even on malformed strings. Minimality makes
-- v unique. No external advice about recurrence enters this decoder.
def reached (y q x v : ℕ) := 0 < v ∧ (refs v q x).card = readCount y q x
def ready (y a v : ℕ) := len y = width a.unpair.1 a.unpair.2 ∧
  reached y a.unpair.1 a.unpair.2 v ∧
  ¬ ∃ i < v, reached y a.unpair.1 a.unpair.2 i
def ticket (y r : ℕ) := ready y r.unpair.1 r.unpair.2
theorem prTriple {α : Type} [Primcodable α] {y q x : α → ℕ} (f : ℕ → ℕ → ℕ → ℕ)
    (hf : Primrec fun w : ℕ × ℕ × ℕ => f w.1 w.2.1 w.2.2)
    (hy : Primrec y) (hq : Primrec q) (hx : Primrec x) :
    Primrec fun w => f (y w) (q w) (x w) :=
  hf.comp (Primrec.pair hy (Primrec.pair hq hx))
theorem prReached {α : Type} [Primcodable α] {y q x v : α → ℕ}
    (hy : Primrec y) (hq : Primrec q) (hx : Primrec x) (hv : Primrec v) :
    PrimrecPred fun w => reached (y w) (q w) (x w) (v w) :=
  by
    unfold reached
    have A := prTriple (fun t q x => (refs t q x).card) prRefs hv hq hx
    have B := prTriple readCount prRead hy hq hx
    exact (nat_lt.comp (const 0) hv).and (Primrec.eq.comp A B)
theorem prTicket : PrimrecRel ticket := by
  have a : Primrec fun w : ℕ × ℕ => w.2.unpair.1.unpair :=
    unpair.comp (fst.comp (unpair.comp snd))
  have v : Primrec fun w : ℕ × ℕ => w.2.unpair.2 := snd.comp (unpair.comp snd)
  unfold ticket ready
  apply (Primrec.eq.comp (prLen.comp fst) (prWidth.comp (fst.comp a) (snd.comp a))).and
  apply (prReached fst (fst.comp a) (snd.comp a) v).and
  apply PrimrecPred.not;apply prExists v
  exact prReached (fst.comp fst) (fst.comp (a.comp fst)) (snd.comp (a.comp fst)) snd

theorem uniqueTicket {y r t} (h : ticket y r) (g : ticket y t) : r=t := by
  have e := width_inj (h.1.symm.trans g.1)
  have ha : r.unpair.1 = t.unpair.1 := by
    simpa using congrArg₂ Nat.pair e.1 e.2
  unfold ticket at h g
  rw [ha] at h
  have hb : r.unpair.2 = t.unpair.2 := by
    rcases lt_trichotomy r.unpair.2 t.unpair.2 with l|l|l
    · exact (g.2.2 ⟨_,l,h.2.1⟩).elim
    · exact l
    · exact (h.2.2 ⟨_,l,g.2.1⟩).elim
  simpa using congrArg₂ Nat.pair ha hb

def decodeZ (F : ℕ → ℕ → ℕ) (_y r : ℕ) := F r.unpair.1.unpair.1 r.unpair.2
theorem decodeCost {U} {h : Optimal U} {F b} (hf : Strings h F b) :
    ∃ c, ∀ y r, ticket y r → complexity h (decodeZ F y r) ≤ complexity h y + c := by
  apply transform h _ prTicket
  · intro y r t hr ht;rw [uniqueTicket hr ht]
  · exact hf.1.comp₂ (fst.comp₂ (unpair.comp₂ (fst.comp₂ (unpair.comp₂ .right))))
      (snd.comp₂ (unpair.comp₂ .right))

theorem recover {U} {h : Optimal U} {F b} (hf : Strings h F b)
    {q x} (hq : 0 < q) (hb : b ≤ q) (hx : 0 < x) (hr : Recurrent (2*q) x) :
    ∃ r, ticket (initial Split (width q x)) r ∧
      number q ≤ complexity h (decodeZ F (initial Split (width q x)) r) := by
  let y := initial Split (width q x)
  obtain ⟨t,ht⟩ := eventually_final q x
  have ex : ∃ v, reached y q x v := by
    refine ⟨t+1,by omega,?_⟩
    unfold y
    rw [read_correct hq hx,refSet_card,ht _ (by omega)]
  let v := Nat.find ex
  have hit : reached y q x v := Nat.find_spec ex
  have rt : ready y (Nat.pair q x) v := by
    rw [ready,Nat.unpair_pair]
    exact ⟨initial_len ..,hit,by rintro ⟨i,hi,hh⟩;exact (Nat.find_min ex hi) hh⟩
  refine ⟨Nat.pair (Nat.pair q x) v,by rw [ticket,Nat.unpair_pair];exact rt,?_⟩
  rw [decodeZ,Nat.unpair_pair,Nat.unpair_pair]
  -- Counting gives equality of finite sets. A later stable string at
  -- this recurrent type must therefore already occur somewhere through v.
  have final : refs v q x = finalCodes q x := by
    apply Finset.eq_of_subset_of_card_le (fun c hc => mem_final.mpr ⟨v,hc⟩)
    rw [hit.2,← refSet_card]
    exact (read_correct hq hx).ge
  obtain ⟨z,_,hk,l,hl⟩ := hf.2.2.1 q hq
  obtain ⟨s,hs,he⟩ := hr (v+l)
  have here : typ (2*q+1) s ∈ refs v q x := by
    rw [final,mem_final]
    exact ⟨s,mem_refs.mpr ⟨s,by omega,le_rfl,he.symm,rfl⟩⟩
  obtain ⟨u,hu,huv,_,e⟩ := mem_refs.mp here
  -- u ≤ v < s. The matching refinement gives F(q,u)=F(q,s).
  -- Squeeze the stopping value between these equal endpoints.
  have same := hf.2.2.2 q hb u s hu (by omega) e
  have mono := hf.2.1 q
  have eq := le_antisymm (mono (show v ≤ s by omega)) (same ▸ mono huv : F q s ≤ F q v)
  rw [eq,hl _ (by omega)]
  exact hk

