module

public import V14.Base

@[expose] public section

/-!
# The external algorithm for (2)

For fixed δ, compute ordinals, recognize positive ordinal triples and
evaluate bounded quantifiers by finite search. Search each witness
component below level H_t with H_t = ⌊t/16⌋. `prJ` proves that the
whole sequence of stage bits is primitive recursive in e,t. `prJ2` in
Core.lean includes i as well. The internal formula used by Lemma 6 must
also work in V_(2t+2), a separate size requirement handled in Compile.lean.
-/
namespace V14Audit
open HFSplit Classical Primrec
noncomputable section
set_option maxHeartbeats 1000000

theorem prOrd : Primrec ord := by
  refine (nat_rec₁ (f := fun _ x => x + 2^x) 0
    (nat_add.comp₂ .right (prPow.comp₂ .right))).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [ord, Nat.or_two_pow_eq_add_of_lt Nat.lt_two_pow_self,← ih]

theorem atom_iff (A : Oracle) (x y z) :
    atomX A x y z ↔ ∃ q < x+1, ∃ n < y+1, ∃ k < z+1, 0 < q ∧ 0 < n ∧ 0 < k ∧
      ord q = x ∧ ord n = y ∧ ord k = z ∧ A (query q n k) := by
  constructor
  · rintro ⟨a,rfl,rfl,rfl,ha⟩
    exact ⟨_,Nat.lt_succ_of_le (ord_strict.id_le (Q a)),_,Nat.lt_succ_of_le (ord_strict.id_le (N a)),
      _,Nat.lt_succ_of_le (ord_strict.id_le (K a)),Nat.succ_pos _,Nat.succ_pos _,Nat.succ_pos _,
      rfl,rfl,rfl,by simpa only [id,query_decode] using ha⟩
  · rintro ⟨q,_,n,_,k,_,hq,hn,hk,rfl,rfl,rfl,h⟩
    obtain ⟨a,b,c⟩ := decode_query hq hn hk
    exact ⟨_,congrArg ord a,congrArg ord b,congrArg ord c,h⟩

variable {W : Type} [Primcodable W] {x y z t : W → ℕ}
theorem prAtomX (ht : Primrec t) (hx : Primrec x) (hy : Primrec y) (hz : Primrec z) :
    PrimrecPred fun w => atomX (stage (t w)) (x w) (y w) (z w) := by
  simp only [atom_iff]
  apply prExists (succ.comp hx)
  apply prExists (succ.comp (hy.comp fst))
  apply prExists (succ.comp (hz.comp (fst.comp fst)))
  have q : Primrec (fun w : ((W × ℕ) × ℕ) × ℕ => w.1.1.2) := snd.comp (fst.comp fst)
  have n : Primrec (fun w : ((W × ℕ) × ℕ) × ℕ => w.1.2) := snd.comp fst
  have u : Primrec (fun w : ((W × ℕ) × ℕ) × ℕ => w.1.1.1) := fst.comp (fst.comp fst)
  apply (nat_lt.comp (const 0) q).and;apply (nat_lt.comp (const 0) n).and
  apply (nat_lt.comp (const 0) snd).and
  apply (Primrec.eq.comp (prOrd.comp q) (hx.comp u)).and
  apply (Primrec.eq.comp (prOrd.comp n) (hy.comp u)).and
  apply (Primrec.eq.comp (prOrd.comp snd) (hz.comp u)).and
  exact prStage.comp (ht.comp u) (Primrec₂.natPair.comp (nat_sub.comp q (const 1))
    (Primrec₂.natPair.comp (nat_sub.comp n (const 1)) (nat_sub.comp snd (const 1))))

theorem prEval {m} (p : BF m) {v : W → Fin m → ℕ} (ht : Primrec t)
    (hv : ∀ i, Primrec fun w => v w i) :
    PrimrecPred fun w => p.sat (fun _ => True) (stage (t w)) (v w) := by
  induction p generalizing W with
  | eq i j => exact Primrec.eq.comp (hv i) (hv j)
  | mem i j => exact Primrec.eq.comp (prBit.comp (hv j) (hv i)) (const true)
  | ask i j k => exact prAtomX ht (hv i) (hv j) (hv k)
  | neg _ ih => exact (ih ht hv).not
  | conj _ _ ih jh => exact (ih ht hv).and (jh ht hv)
  | exIn j p ih =>
    have h : PrimrecPred fun w => ∃ u < v w j, (v w j).testBit u = true ∧
        p.sat (fun _ => True) (stage (t w)) (Fin.cons u (v w)) := by
      apply prExists (hv j)
      apply (Primrec.eq.comp (prBit.comp ((hv j).comp fst) snd) (const true)).and
      apply ih (ht.comp fst)
      intro i; cases i using Fin.cases with
      | zero => exact snd
      | succ i => simpa using (hv i).comp (fst (β := ℕ))
    exact h.of_eq fun w => by
      simp only [BF.sat,true_and];exact exists_congr fun _ => and_iff_right_of_imp fun h => mem_smaller h.1

def Fit {n} (t : ℕ) (w : Fin n → ℕ) := ∀ i, w i < level (t/16)
def Trial {m n} (p : BF m) (t : ℕ) (f : (Fin n → ℕ) → Fin m → ℕ) :=
  ∃ w, Fit t w ∧ p.sat (fun _ => True) (stage t) (f w)

theorem prTrial {n m} (p : BF m) {f : W → (Fin n → ℕ) → Fin m → ℕ} (ht : Primrec t)
    (hf : ∀ {U : Type} [Primcodable U] {a : U → W} {b : U → Fin n → ℕ}, Primrec a →
      (∀ i, Primrec fun u => b u i) → ∀ j, Primrec fun u => f (a u) (b u) j) :
    PrimrecPred fun w => Trial p (t w) (f w) := by
  induction n generalizing W with
  | zero =>
    apply (prEval p (v := fun w => f w Fin.elim0) ht (hf .id (fun i => i.elim0))).of_eq
    intro w
    exact ⟨fun h => ⟨_,fun i => i.elim0,h⟩,by rintro ⟨v,_,h⟩;rwa [Subsingleton.elim v Fin.elim0] at h⟩
  | succ n ih =>
    have h : PrimrecPred fun w => ∃ u < level (t w/16),
        Trial p (t w) (fun v : Fin n → ℕ => f w (Fin.cons u v)) := by
      apply prExists (prTower.comp (const 0) (nat_div.comp ht (const 16)))
      apply ih (ht.comp fst)
      intro U _ a b ha hb
      apply hf (fst.comp ha)
      intro i;cases i using Fin.cases with
      | zero => exact snd.comp ha
      | succ i => simpa using hb i
    apply h.of_eq; intro w
    constructor
    · rintro ⟨u,hu,v,hv,h'⟩
      refine ⟨Fin.cons u v,?_,h'⟩
      intro i;cases i using Fin.cases <;> simp [hu,show ∀ i, v i < _ from hv]
    · rintro ⟨v,hv,h'⟩
      exact ⟨v 0,hv _,fun i => v i.succ,fun i => hv _,by
        convert h';funext i;cases i using Fin.cases <;> rfl⟩

theorem stage_iff {n} (p : BF (n+1)) (e t) : J (semantic p) e t ↔
    64 ≤ t ∧ e < t/16 ∧ Trial p t (env (n := n) e) := by
  constructor
  · rintro ⟨w,ht,h,hs⟩
    have hw := height_iff.mp (show height e w ≤ t/16 from h)
    exact ⟨ht,ord_mem.mp (hw 0),w,fun i => by simpa [env] using hw i.succ,hs⟩
  · rintro ⟨ht,he,w,hw,hs⟩
    refine ⟨w,ht,height_iff.mpr ?_,hs⟩
    intro i;cases i using Fin.cases <;> simp [env,ord_mem,he,show ∀ i, w i < _ from hw]

theorem prJ {n} (p : BF (n+1)) : PrimrecRel (J (semantic p)) := by
  unfold PrimrecRel
  simp only [stage_iff]
  apply (nat_le.comp (const 64) snd).and
  apply (nat_lt.comp fst (nat_div.comp snd (const 16))).and
  apply prTrial p (f := fun w => env (n := n) w.1) snd
  intro U _ a b ha hb j
  cases j using Fin.cases with
  | zero => exact prOrd.comp (fst.comp ha)
  | succ i => simpa [env] using hb i
end
end V14Audit
