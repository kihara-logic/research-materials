module
public import NonKTrivial.Incompressible
public import V14.Jensen
public import V14.Effective
@[expose] public section
namespace NK
open HFSplit Primrec
noncomputable section
open Classical
set_option maxHeartbeats 2000000

open V14Audit HF14
/-!
# The two sets C⁰ and C¹ and their common certificate
Only first occurrences contribute. Encode V_(2i) itself as a member,
rather than the ordinal i. With t known all candidates are bounded by
size(t+1). The HF graph below is fixed independently of the input q.
The same witness bounds the two computations and the two conversions
from numerical Ackermann codes to actual sets.
-/
def digit (y j : ℕ) := (y+1).testBit (len y - 1 - j)
theorem prDigit : Primrec₂ digit :=
  prBit.comp₂ (succ.comp₂ .left) (nat_sub.comp₂
    (nat_sub.comp₂ (prLen.comp₂ .left) (.const 1)) .right)
variable (U : Machine)
def marked (b : Bool) (q t u : ℕ) := ∃ i < t+1, New q i ∧ domain i = u ∧
  digit (raw U q t) (cnt q (i-1)) = b
def column (b : Bool) (q t : ℕ) :=
  pack (fun u => decide (marked U b q t u)) (size (t+1))
theorem column_bit (b q t u) : B (column U b q t) u ↔ marked U b q t u := by
  unfold B column
  by_cases h : u < size (t+1)
  · rw [bit_pack h,decide_eq_true_eq]
  · rw [Nat.testBit_lt_two_pow ((pack_lt _ _).trans_le (Nat.pow_le_pow_right
      (by decide) (le_of_not_gt h)))]
    refine ⟨by simp,?_⟩
    rintro ⟨i,hi,_,rfl,_⟩
    exact (h (domain_lt hi)).elim
theorem prCol (b) : Primrec₂ (column U b) := by
  change Primrec fun w : ℕ × ℕ => column U b w.1 w.2
  unfold column
  apply prPack _ (prSize.comp (succ.comp snd))
  apply PrimrecPred.decide
  unfold marked
  apply prExists (succ.comp (snd.comp fst))
  have q : Primrec fun w : ((ℕ × ℕ) × ℕ) × ℕ => w.1.1.1 := fst.comp (fst.comp fst)
  have t : Primrec fun w : ((ℕ × ℕ) × ℕ) × ℕ => w.1.1.2 := snd.comp (fst.comp fst)
  have j := prCnt.comp q (nat_sub.comp snd (const 1))
  exact (nat_lt.comp j (prCnt.comp q snd)).and
    ((Primrec.eq.comp (nat_sub.comp (prPow.comp (prSize.comp snd)) (const 1)) (snd.comp fst)).and
     (Primrec.eq.comp (prDigit.comp ((prRaw U).comp q t) j) (const b)))

theorem output {W : Type} {C : Ctx W} {q t u : W → ℕ}
    (hq : Num C q) (ht : Num C t) (hu : V C u) (b) :
    S C fun w => u w = column U b (q w) (t w) := by
  apply S.bind (x := fun w => column U b (q w) (t w)) (F := fun w y => u w = y)
  · exact hq.up.pr2 ht.up Num.last (prCol U b)
  · exact S.ack Num.last hu.up

abbrev graphCtx : Ctx (ℕ × ℕ × ℕ × ℕ) where
  k := 5
  a w z := ![z,w.2.2.2,w.2.2.1,w.2.1,w.1]
  A _ := empty
  idx := 0
  atB _ _ := rfl
def Correct (x t c d : ℕ) := ∃ q v : ℕ, x = ord q ∧ t = ord v ∧
  q ≠ 0 ∧ v ≠ 0 ∧ c = column U false q v ∧ d = column U true q v
def Check (p : BF 5) (x t c d z : ℕ) :=
  p.sat (fun _ => True) empty ![z,d,c,t,x]
def Graph (p : BF 5) := ∀ x t c d, (∃ z, Check p x t c d z) ↔ Correct U x t c d

theorem graph_exists : ∃ p, Graph U p := by
  have x : V graphCtx Prod.fst := ⟨4,fun _ _ => rfl⟩
  have t : V graphCtx (fun w => w.2.1) := ⟨3,fun _ _ => rfl⟩
  have c : V graphCtx (fun w => w.2.2.1) := ⟨2,fun _ _ => rfl⟩
  have d : V graphCtx (fun w => w.2.2.2) := ⟨1,fun _ _ => rfl⟩
  have h : S graphCtx fun w => Correct U w.1 w.2.1 w.2.2.1 w.2.2.2 := by
    unfold Correct
    apply S.en; apply S.en
    apply S.and (x.up.up.eq Num.last.obj.up).s
    apply S.and (t.up.up.eq Num.last.obj).s
    apply S.and (Num.last.up.zero.not.s)
    apply S.and (Num.last.zero.not.s)
    exact (output U Num.last.up Num.last c.up.up false).and
      (output U Num.last.up Num.last d.up.up true)
  obtain ⟨p,hp⟩ := h
  refine ⟨p,fun a b f g => ?_⟩
  have e := hp (a,b,f,g)
  exact ⟨by rintro ⟨z,hz⟩;exact e.1 z hz,fun h => by
    obtain ⟨l,hl⟩ := e.2 h; exact ⟨_,hl l le_rfl⟩⟩


-- D is witnessed inside M_s. Only the existential witnesses have to
-- fit. The matrix is absolute, so the same record works in every larger
-- universe. In particular maximality is *not* part of the record.
def record (p : BF 5) (s x t c d : ℕ) :=
  x < size s ∧ t < size s ∧ c < size s ∧ d < size s ∧ ∃ z < size s, Check p x t c d z
def seen (p : BF 5) (s q t : ℕ) := ∃ c < size s, ∃ d < size s, record p s (ord q) (ord t) c d
-- t_q(s) is the largest visible positive ordinal t. findGreatest
-- defaults to 0 if there are no witnesses, also when q is missing.
-- Graph correctness excludes t=0 and prevents spurious columns.
def last (p : BF 5) (q s : ℕ) := Nat.findGreatest (seen p s q) (2*s)
def Z (p : BF 5) (q s : ℕ) := raw U q (last p q s)

theorem prLast (p) : Primrec₂ (last p) := by
  change Primrec fun w : ℕ × ℕ => last p w.1 w.2
  apply nat_findGreatest (p := fun w t => seen p w.2 w.1 t) (nat_mul.comp (const 2) snd)
  have sizeP : Primrec fun w : (ℕ × ℕ) × ℕ => size w.1.2 := prSize.comp (snd.comp fst)
  unfold seen record

  
  apply prExists sizeP
  apply prExists (sizeP.comp fst)
  have w : Primrec fun w : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => w.1.1 := fst.comp fst
  have sz := sizeP.comp w
  have x := prOrd.comp (fst.comp (fst.comp w))
  have t := prOrd.comp (snd.comp w)
  apply (nat_lt.comp x sz).and
  apply (nat_lt.comp t sz).and
  apply (nat_lt.comp (snd.comp fst) sz).and
  apply (nat_lt.comp snd sz).and
  apply prExists sz
  have h := prEval p.erase (t := fun _ => 0)
    (v := fun a : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
      ![a.2,a.1.2,a.1.1.2,ord a.1.1.1.2,ord a.1.1.1.1.1]) (const 0)
    (by
      intro i;fin_cases i
      · exact snd
      · exact snd.comp fst
      · exact snd.comp (fst.comp fst)
      · exact t.comp fst
      · exact x.comp fst)
  exact h.of_eq fun _ => p.erased _ _

variable {U} {p : BF 5} {s v q t : ℕ}
theorem seen_lt (h : seen p s q t) : t < 2*s := by
  obtain ⟨_,_,_,_,_,ht,_⟩ := h
  exact ord_mem.mp ht
theorem seen_le (h : seen p s q t) : t ≤ last p q s :=
  Nat.le_findGreatest (P := seen p s q) (seen_lt h).le h
theorem seen_last (h : seen p s q t) : seen p s q (last p q s) :=
  Nat.findGreatest_spec (P := seen p s q) (seen_lt h).le h
theorem at_last (h : last p q s ≠ 0) : seen p s q (last p q s) := by
  by_contra hn
  exact h (Nat.findGreatest_eq_zero_iff.mpr fun i hi _ e => hn (seen_last e))
theorem last_mono (p q) : Monotone (last p q) := by
  intro s v h
  by_cases e : last p q s = 0
  · rw [e];omega
  have hl : size s ≤ size v := level_strict.monotone (by omega : 2*s ≤ 2*v)
  obtain ⟨c,hc,d,hd,hx,ht,_,_,z,hz,hp⟩ := at_last e
  exact seen_le ⟨c,hc.trans_le hl,d,hd.trans_le hl,hx.trans_le hl,ht.trans_le hl,
    hc.trans_le hl,hd.trans_le hl,z,hz.trans_le hl,hp⟩
-- Fix q,t first. The global HF definition supplies a single finite
-- witness for t+1. A level high enough to contain it and all four
-- parameters witnesses a stage beyond t. No modulus is assumed.
theorem unbounded (g : Graph U p) (hq : 0 < q) (t) : ∃ s, t ≤ last p q s := by
  let c := column U false q (t+1)
  let d := column U true q (t+1)
  obtain ⟨z,hz⟩ := (g (ord q) (ord (t+1)) c d).mpr ⟨q,t+1,rfl,rfl,hq.ne',by omega,rfl,rfl⟩
  let s := ord q + ord (t+1) + c + d + z + 1
  have hs : 2*s ≤ size s := level_strict.id_le _
  refine ⟨s,(Nat.le_succ t).trans (seen_le ?_)⟩
  have hs' : ord t.succ < size s := by change ord (t+1) < size s;unfold s at *;omega
  unfold s at *
  exact ⟨c,by omega,d,by omega,by omega,by omega,by omega,by omega,z,by omega,hz⟩

