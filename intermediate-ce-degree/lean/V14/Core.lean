module

public import V14.Main
public import V14.Scott
public import V14.Example

@[expose] public section

/-!
# Statements at the mathematical interfaces

`lemma4_bound` counts realized codes, `lemma5` concerns individual queries,
and `prJ2` checks the indexed event. `lemma10_formula` quantifies a single
formula before all ambient levels, positions and round counts. Finally
`proposition11_partial` translates from program numbers to arbitrary
partial computable functions. The primary theorem using finite graphs
and sets of sentences is `theorem2_paper` in V14.lean.
-/
namespace V14Audit
open HFSplit Classical
noncomputable section
set_option maxHeartbeats 1000000

/-- All realized depth-r types, represented by their complete finite codes. -/
def allTypes (r : ℕ) := (Finset.range (cap r)).filter fun v => ∃ i, 0 < i ∧ typ r i = v

theorem lemma4_bound (r) :
    (allTypes r).card ≤ tower (2*r^2) (r+1) ∧
    (∀ i, 0 < i → typ r i ∈ allTypes r) ∧
    (∀ i j, 0 < i → (typ r i = typ r j ↔ Same r i j)) := by
  have h := Finset.card_le_card (show allTypes r ⊆ Finset.range (cap r) from Finset.filter_subset ..)
  rw [Finset.card_range,cap,bound,zero_add] at h
  exact ⟨h,fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (typ_lt ..),i,hi,rfl⟩,
    fun _ _ hi => typ_iff hi⟩

theorem lemma5 {t u d q n k : ℕ} (ht : t ≤ u) (hs : types d t = types d u)
    (hq : 0 < q) (hn : 0 < n) (hk : 0 < k) (hd : 2*q+1 ≤ d) :
    stage t (query q n k) ↔ stage u (query q n k) := by
  obtain ⟨a,b,c⟩ := decode_query hq hn hk
  rw [stage,stage,a,b,c,low ht hs hd n]

open Primrec in
theorem prJ2 {n} (p : BF (n+2)) :
    PrimrecPred fun w : ℕ × ℕ × ℕ => J2 p w.1 w.2.1 w.2.2 := by
  have h : PrimrecPred fun w : ℕ × ℕ × ℕ =>
      64 ≤ w.2.2 ∧ w.1 < w.2.2/16 ∧ w.2.1 < w.2.2/16 ∧
      Trial p w.2.2 (env2 (n := n) w.1 w.2.1) := by
    apply (nat_le.comp (const 64) (snd.comp snd)).and
    apply (nat_lt.comp fst (nat_div.comp (snd.comp snd) (const 16))).and
    apply (nat_lt.comp (fst.comp snd) (nat_div.comp (snd.comp snd) (const 16))).and
    apply prTrial p (f := fun w => env2 (n := n) w.1 w.2.1) (snd.comp snd)
    intro U _ a b ha hb j
    cases j using Fin.cases with
    | zero => exact prOrd.comp (fst.comp ha)
    | succ j => cases j using Fin.cases with
      | zero => exact prOrd.comp (fst.comp (snd.comp ha))
      | succ j => simpa [env2] using hb j
  apply h.of_eq;intro w
  constructor
  · rintro ⟨ht,he,hi,v,hv,hh⟩
    refine ⟨ht,v,?_,hh⟩
    intro i;cases i using Fin.cases with
    | zero => exact ord_lt he
    | succ i => cases i using Fin.cases with
      | zero => exact ord_lt hi
      | succ i => simpa [env2] using hv i
  · rintro ⟨ht,v,hv,hh⟩
    exact ⟨ht,ord_mem.mp (hv 0),ord_mem.mp (hv (Fin.succ 0)),v,
      fun i => by simpa [env2] using hv i.succ.succ,hh⟩

open HFSplit.FO in
theorem lemma10_formula :
    ∃ f : Form 3, ∀ s i j r, 64 ≤ s → 0 < i → i < s → 0 < j → j < s →
      0 < r → r ≤ s/4 → (f.sat (size s) [ord i,ord j,ord r] ↔ Same r i j) := by
  let C : Ctx (ℕ × ℕ × ℕ × ℕ) := {
    k := 3
    s := Prod.fst
    a := fun w => [ord w.2.1,ord w.2.2.1,ord w.2.2.2]
    ok := fun w => 64 ≤ w.1 ∧ w.2.1 < w.1 ∧ w.2.2.1 < w.1 ∧ w.2.2.2 ≤ w.1/4
    big := fun _ h => (by decide : 33 ≤ 64).trans h.1 }
  have arg (x : ℕ × ℕ × ℕ × ℕ → ℕ) (k : Fin 3)
      (hx : ∀ w, C.ok w → x w < w.1) (he : ∀ w, (C.a w).getD k 0 = ord (x w)) :
      I C x :=
    ⟨T.var (i := k) (fun w h => ord_lt (by have := hx w h;change _ < 2*w.1;omega))
      (fun w _ => he w),fun w h => by
        have := hx w h; have hh : 64 ≤ w.1 := h.1;change _ < 2*w.1-2;omega⟩
  have hi := arg (fun w => w.2.1) 0 (fun _ h => h.2.1) (fun _ => rfl)
  have hj := arg (fun w => w.2.2.1) 1 (fun _ h => h.2.2.1) (fun _ => rfl)
  have hr := arg (fun w => w.2.2.2) 2 (fun w h => by
    have : 64 ≤ w.1 := h.1;have : w.2.2.2 ≤ w.1/4 := h.2.2.2;omega) (fun _ => rfl)
  obtain ⟨f,hf⟩ := D.match14 ⟨hr,fun _ h => h.2.2.2⟩ hi hj (fun _ h => h.2.1) (fun _ h => h.2.2.1)
  exact ⟨f,fun s i j r hs hp his _ hjs _ hrs =>
    (hf (s,i,j,r) ⟨hs,his,hjs,hrs⟩).trans ((match14_iff ((by decide : 33 ≤ 64).trans hs) hrs his hjs hp).trans (typ_iff hp))⟩

/-- Proposition 11 directly for mathlib partial computable functions. -/
theorem proposition11_partial {g : ℕ × ℕ →. ℕ} (hg : Partrec g)
    (sound : ∀ q n v, 0 < q → 0 < n → v ∈ g (q,n) → Exact q n v) :
    ∃ c, ∀ q ≥ c, ∀ n, 0 < n → Recurrent (2*q) n → ¬(g (q,n)).Dom := by
  obtain ⟨a,ha⟩ := Nat.Partrec.Code.exists_code.mp hg
  have he (q n : ℕ) : Nat.Partrec.Code.eval a (Encodable.encode (q,n)) = g (q,n) := by
    rw [ha];apply Part.ext;intro v
    simp [Part.mem_map_iff]
  have hp : predicts a := fun q n v hq hn h => sound q n v hq hn (by rwa [← he])
  obtain ⟨c,hc⟩ := proposition11 hp
  exact ⟨c,fun q hq n hn hr => by rw [← he];exact hc _ hq _ hn hr⟩

/-- Definition 1 as a predicate, so the final theorem also has a direct
    statement about sentences with no reference to type codes. -/
def refinement (x : ℕ) := Witnesses (Q x) (N x) (K x)
theorem theorem2_sentences :
    REPred refinement ∧ degree empty < degree refinement ∧ degree refinement < degree Halt ∧
      TruthTable (Jump refinement) Halt := by
  rw [show refinement = Split from funext fun x => propext (split_iff x).symm]
  exact theorem2_mathlib
end
end V14Audit
