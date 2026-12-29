module
public import V14.Test
public import V14.Jump

@[expose] public section

/-!
# From c.e. relations on numbers to mixed inputs (e,σ)

Use the Ackermann enumeration of HF. `Convert n u` checks a finite
decoding table through n, processing only smaller indices as members.
`convert_iff` identifies the resulting HF code u with n. A numerical input
itself is represented by `ord n`, which is generally different from n.
Thus `S.ack` and `sigma1_HF` allow σ to be given directly as an HF object.

`BF.erase` evaluates oracle atoms at the empty oracle and removes them
syntactically. This gives an oracle-free first conjunct for (7) and an
oracle-free agreement test for Proposition 11. The last section treats
exact initial-segment logs. For general graphs use `equation7_paper`.
-/
namespace V14Audit
open HFSplit
/-- Delete oracle atoms syntactically for §5. -/
def BF.erase {n} : BF n → BF n
  | .eq i j => .eq i j
  | .mem i j => .mem i j
  | .ask i _ _ => .neg (.eq i i)
  | .neg p => .neg p.erase
  | .conj p q => .conj p.erase q.erase
  | .exIn j p => .exIn j p.erase

theorem BF.erased {n} (p : BF n) (v : Fin n → ℕ) (A) :
    p.erase.sat (fun _ => True) A v ↔ p.sat (fun _ => True) empty v := by
  induction p with
  | eq | mem => rfl
  | ask => simp [erase,sat,atomX,empty]
  | neg _ ih => exact not_congr (ih _)
  | conj _ _ ih jh => exact and_congr (ih _) (jh _)
  | exIn j p ih => exact exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ => ih _

end V14Audit

namespace V14Comparison
open V14Audit

/-- Syntactic absence of oracle atoms, including those under negation. -/
def freeOfOracle {k} : BF k → Prop
  | .eq .. | .mem .. => True
  | .ask .. => False
  | .neg p | .exIn _ p => freeOfOracle p
  | .conj p q => freeOfOracle p ∧ freeOfOracle q

theorem erase_free {k} (p : BF k) : freeOfOracle p.erase := by
  induction p with
  | eq | mem | ask => trivial
  | neg _ h | exIn _ _ h => exact h
  | conj _ _ h g => exact ⟨h,g⟩

def occursAt {k} : BF k → Fin k → Prop
  | .eq i j, a | .mem i j, a => i = a ∨ j = a
  | .ask i j l, a => i = a ∨ j = a ∨ l = a
  | .neg p, a => occursAt p a
  | .conj p q, a => occursAt p a ∨ occursAt q a
  | .exIn j p, a => j = a ∨ occursAt p a.succ

end V14Comparison

/- The HF coding theorem quoted in §3. The bijection is the inverse of
   Ackermann coding. A number as an ordinal and the HF object with that
   numerical code are different inputs to the graph formula. -/
namespace HF14
open V14Audit HFSplit Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {W : Type} {C : Ctx W} {x y z r : W → ℕ}

def DecodeStep (r j u : ℕ) :=
  Read r (ord j) u ∧
  (∀ i < j, ∃ v, Read r (ord i) v ∧ (B u v ↔ B j i)) ∧
  ∀ v, B u v → ∃ i, B (ord j) (ord i) ∧ Read r (ord i) v

def Convert (n u : ℕ) := ∃ m, m = n+1 ∧ ∃ r, Read r (ord n) u ∧
  ∀ j < m, ∃ v, DecodeStep r j v

theorem convert_iff (n u) : Convert n u ↔ u = n := by
  constructor
  · rintro ⟨_,rfl,r,hu,h⟩
    have aux (j) (hj : j < n+1) : Read r (ord j) j := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        obtain ⟨v,hv,ha,hb⟩ := h j hj
        have eq : v = j := by
          apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr
          by_cases hij : i < j
          · obtain ⟨w,hw,he⟩ := ha i hij
            obtain rfl := (ih i hij (by omega)).2 _ hw.1
            exact he
          · apply iff_of_false _ (fun h' => hij (mem_smaller h'))
            intro h'
            obtain ⟨a,hh,hr⟩ := hb i h'
            obtain ⟨k,hk,he⟩ := (bit_ord j _).mp hh
            obtain rfl := ord_strict.injective he
            exact hij (((ih k hk (by omega)).2 _ hr.1).symm ▸ hk)
        rwa [eq] at hv
    exact (aux n (Nat.lt_succ_self n)).2 _ hu.1
  · intro hu;subst u
    obtain ⟨t,ht⟩ := finite_image (n+1) (fun i => kp (ord i) i)
    have aux (i) (hi : i < n+1) : Read t (ord i) i := by
      refine ⟨(ht _).mpr ⟨i,hi,rfl⟩,?_⟩
      intro v hv
      obtain ⟨k,_,he⟩ := (ht _).mp hv
      exact (kp_inj he).2.trans (ord_strict.injective (kp_inj he).1).symm
    refine ⟨_,rfl,t,aux n (Nat.lt_succ_self _),fun j hj =>
      ⟨j,aux j hj,fun i hi => ⟨i,aux i (hi.trans hj),Iff.rfl⟩,?_⟩⟩
    intro v hv
    exact ⟨v,(bit_ord _ _).mpr ⟨_,mem_smaller hv,rfl⟩,aux v ((mem_smaller hv).trans hj)⟩

theorem S.testbit (hj : Num C x) (hi : Num C y) (hu : V C z) (hv : V C r) :
    S C fun w => (B (z w) (r w) ↔ B (x w) (y w)) := by
  have hp : Primrec₂ (fun a b : ℕ => (a.testBit b).toNat) :=
    (show Primrec Bool.toNat from Primrec.dom_bool _).comp prBit
  have hh : S C fun w => ∃ b, b = ((x w).testBit (y w)).toNat ∧ (B (z w) (r w) ↔ b ≠ 0) := by
    apply S.en;apply S.and (hj.up.pr2 hi.up Num.last hp)
    have d : D C.num (fun w => B (z w.1) (r w.1)) := hu.up.bit hv.up
    exact ((d.imp Num.last.zero.not).and (Num.last.zero.not.imp d)).s.iff
      fun _ => iff_iff_implies_and_implies.symm
  exact hh.iff fun _ => by simp [B]

theorem S.decodeStep (hr : V C r) (hj : Num C x) (hu : V C y) :
    S C fun w => DecodeStep (r w) (x w) (y w) := by
  unfold DecodeStep
  apply S.and (hr.record hj.obj hu).s;apply S.and
  · apply S.all hj;apply S.ex
    exact (hr.up.up.record Num.last.obj.up V.last).s.and
      (S.testbit hj.up.up Num.last.up hu.up.up V.last)
  · apply S.allIn hu;apply S.en
    exact ((hj.obj.up.up.bit Num.last.obj).and (hr.up.up.record Num.last.obj V.last.up)).s

theorem S.ack (hx : Num C x) (hy : V C y) : S C fun w => y w = x w := by
  suffices S C fun w => Convert (x w) (y w) from this.iff fun _ => convert_iff ..
  unfold Convert
  apply S.en;apply S.and (hx.up.succ Num.last).s;apply S.ex
  apply S.and (V.last.record hx.obj.up.up hy.up.up).s
  apply S.all Num.last.up;apply S.ex
  exact S.decodeStep V.last.up.up Num.last.up V.last

theorem S.hf_re {P : ℕ × ℕ → Prop} (hp : REPred P) (hx : Num C x) (hy : V C y) :
    S C fun w => P (x w,y w) := by
  obtain ⟨c,hc⟩ := re_code hp
  have h : S C fun w => ∃ n, y w = n ∧
      (Nat.Partrec.Code.eval c (Encodable.encode (x w,n))).Dom := by
    apply S.en;apply S.and (S.ack Num.last hy.up)
    exact hx.up.halts Num.last (Primrec.const c) (f := fun a b => Encodable.encode (a,b))
      (Primrec.encode.comp₂ Primrec₂.pair)
  exact h.iff fun _ => by simp only [hc,exists_eq_left' ]

theorem sigma1_HF {P : ℕ × ℕ → Prop} (hp : REPred P) :
    ∃ p : BF 3, ∀ e u A, P (e,u) ↔
      ∃ b, p.sat (fun _ => True) A ![ord e,u,b] := by
  have hx : Num raw Prod.fst := ⟨(0 : Fin 3),fun _ _ => rfl⟩
  have hy : V raw (fun w => w.2.1) := ⟨(1 : Fin 3),fun _ _ => rfl⟩
  obtain ⟨p,hs⟩ := S.hf_re hp hx hy
  refine ⟨p.erase,fun e u A => ?_⟩
  change P (e,u) ↔ ∃ b, (p : BF 3).erase.sat (fun _ => True) A ![ord e,u,b]
  rw [show (∃ b, (p : BF 3).erase.sat (fun _ => True) A ![ord e,u,b]) ↔ (∃ b, (p : BF 3).sat (fun _ => True) empty ![ord e,u,b]) from exists_congr fun b => p.erased _ _]
  have h := hs (e,u,empty)
  exact ⟨fun he => by obtain ⟨l,hl⟩ := h.2 he;exact ⟨_,hl l le_rfl⟩,
    by rintro ⟨b,hb⟩;exact h.1 b hb⟩
open Primrec in
theorem prDuo : Primrec₂ duo := by
  let f (p : ℕ × ℕ) (i : ℕ) := decide (p.1 = i ∨ p.2 = i)
  have h : Primrec₂ f := PrimrecPred.decide
    ((Primrec.eq.comp (fst.comp fst) snd).or (Primrec.eq.comp (snd.comp fst) snd))
  apply (prPack h (succ.comp (nat_add.comp fst snd))).of_eq
  rintro ⟨x,y⟩;apply Nat.eq_of_testBit_eq;intro i
  change (pack (f (x,y)) (x+y+1)).testBit i = (duo x y).testBit i
  apply Bool.eq_iff_iff.mpr
  refine Iff.trans ?_ duo_bit.symm
  by_cases hi : i < x+y+1
  · rw [bit_pack hi];simp [f]
  · rw [Nat.testBit_lt_two_pow ((pack_lt _ _).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)))]
    simp;omega
open Primrec in
theorem prKP : Primrec₂ kp :=
  prDuo.comp (prDuo.comp fst fst) (prDuo.comp fst snd)

open Primrec in
theorem prEntry : Primrec₂ entry :=
  prKP.comp (prKP.comp (prOrd.comp (prQ.comp snd))
    (prKP.comp (prOrd.comp (prN.comp snd)) (prOrd.comp (prK.comp snd)))) (prOrd.comp prVal)

open Primrec in
theorem prLog : PrimrecRel Log := by
  have h : PrimrecPred fun p : ℕ × ℕ =>
      (¬ ∃ i < (L p.1).length, ¬B p.2 (entry p.1 i)) ∧
      ¬ ∃ z < p.2, B p.2 z ∧ ¬ ∃ i < (L p.1).length, z = entry p.1 i := by
    apply PrimrecPred.and
    · apply PrimrecPred.not; apply prExists (list_length.comp (prL.comp fst))
      exact (Primrec.eq.comp (prBit.comp (snd.comp fst) (prEntry.comp (fst.comp fst) snd)) (const true)).not
    · apply PrimrecPred.not;apply prExists snd
      apply (Primrec.eq.comp (prBit.comp (snd.comp fst) snd) (const true)).and
      apply PrimrecPred.not;apply prExists (list_length.comp (prL.comp (fst.comp fst)))
      exact Primrec.eq.comp (snd.comp fst) (prEntry.comp (fst.comp (fst.comp fst)) snd)
  apply h.of_eq;intro p
  constructor
  · rintro ⟨h1,h2⟩ z
    constructor
    · intro hz;by_contra hh;exact h2 ⟨z,mem_smaller hz,hz,hh⟩
    · rintro ⟨i,hi,rfl⟩;by_contra hh;exact h1 ⟨i,hi,hh⟩
  · intro hh
    exact ⟨by rintro ⟨i,hi,hb⟩;exact hb ((hh _).mpr ⟨i,hi,rfl⟩),
      by rintro ⟨z,_,hz,hb⟩;exact hb ((hh _).mp hz)⟩

open Primrec Nat.Partrec Nat.Partrec.Code in
theorem runs_re : REPred (fun p : ℕ × ℕ => Runs p.1 p.2) := by
  let F (p : ℕ × ℕ) (z : ℕ) := Log z.unpair.1 p.2 ∧
    (evaln z.unpair.2 (Denumerable.ofNat Code p.1)
       (Encodable.encode (p.1,L z.unpair.1))).isSome = true
  have hp : PrimrecRel F := by
    have e : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := fst.comp fst
    have l : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2.unpair.1) := fst.comp (unpair.comp snd)
    apply (prLog.comp l (snd.comp fst)).and
    exact Primrec.eq.comp (option_isSome.comp (primrec_evaln.comp (Primrec.pair
      (Primrec.pair (snd.comp (unpair.comp snd)) ((Primrec.ofNat Code).comp e))
      (Primrec.encode.comp (Primrec.pair e (prL.comp l)))))) (Primrec.const true)
  apply (reExists hp).of_eq;intro p
  constructor
  · rintro ⟨z,hz,ht⟩
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ht
    exact ⟨_,hz,Part.dom_iff_mem.mpr ⟨v,evaln_sound hv⟩⟩
  · rintro ⟨l,hl,h⟩
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp h
    obtain ⟨t,ht⟩ := evaln_complete.mp hv
    exact ⟨Nat.pair l t,by simp only [F,Nat.unpair_pair];exact ⟨hl,Option.isSome_iff_exists.mpr ⟨v,ht⟩⟩⟩

theorem equation7 : ∃ p : BF 3, ∀ A e, Jump A e ↔
    ∃ w : Fin 2 → ℕ, p.sat (fun _ => True) A (env e w) := by
  have hx : Num raw Prod.fst := ⟨(0 : Fin 3),fun _ _ => rfl⟩
  have hy : V raw (fun w => w.2.1) := ⟨(1 : Fin 3),fun _ _ => rfl⟩
  obtain ⟨p,hp⟩ := (S.hf_re runs_re hx hy).and (D.checks hy).s
  refine ⟨p,fun A e => ?_⟩
  rw [finite_jump]
  constructor
  · rintro ⟨σ,hσ⟩
    obtain ⟨l,hl⟩ := (hp (e,σ,A)).2 hσ
    exact ⟨![σ,univ l],hl _ le_rfl⟩
  · rintro ⟨w,hw⟩
    have he : env e w = raw.a (e,w 0,A) (w 1) := by funext i;fin_cases i <;> rfl
    rw [he] at hw
    exact ⟨_,(hp (e,w 0,A)).1 (w 1) hw⟩
end
end HF14
