module

public import V14.Rec
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Numerical semidecision and finite information for (7)

An ordinary program halts exactly when some finite-time evaluation succeeds.
The bounded evaluator is primitive recursive, so the graph construction
yields `numerical`. Proposition 11 uses it on (q,i).

For the jump, represent a finite answer by the nested ordered pair
((q,(n,k)),v). `D.unpack` reads both coordinates within a member of the pair.
`Checks` tests each recorded answer against the oracle, using negative
answers as well as positive ones. The other conjunct must enforce the
record format and bit values. `finite_jump` first treats initial segments.
V14/Records.lean extends the argument to arbitrary finite partial graphs.
-/
namespace HF14
open V14Audit HFSplit Classical List.Vector Encodable Nat.Partrec Nat.Partrec.Code
noncomputable section
set_option maxHeartbeats 600000
variable {W : Type} {C : Ctx W} {x y z t : W → ℕ}

theorem Num.pr {f : ℕ → ℕ} (hx : Num C x) (hy : Num C y) (hf : Primrec f) :
    S C fun w => y w = f (x w) := by
  have hp : Primrec (fun v : List.Vector ℕ 1 => f v.head) := hf.comp Primrec.vector_head
  apply graph (Nat.Primrec'.of_prim hp) (v := fun w => x w ::ᵥ nil) _ hy
  intro i;fin_cases i;exact hx

theorem Num.pr2 {f : ℕ → ℕ → ℕ} (hx : Num C x) (hy : Num C y) (hz : Num C z)
    (hf : Primrec₂ f) : S C fun w => z w = f (x w) (y w) := by
  have hp : Primrec (fun v : List.Vector ℕ 2 => f v.head v.tail.head) :=
    hf.comp Primrec.vector_head (Primrec.vector_head.comp Primrec.vector_tail)
  apply graph (Nat.Primrec'.of_prim hp) (v := fun w => x w ::ᵥ y w ::ᵥ nil) _ hz
  intro i;fin_cases i;exact hx;exact hy

theorem S.bind {F : W → ℕ → Prop} (hx : S C.num fun w => w.2 = x w.1)
    (h : S C.num fun w => F w.1 w.2) : S C fun w => F w (x w) :=
  (S.en (F := fun w i => i = x w ∧ F w i) (hx.and h)).iff fun _ => by simp
theorem Num.halts {c : ℕ → Code} {f : ℕ → ℕ → ℕ} (hx : Num C x) (hy : Num C y)
    (hc : Primrec c) (hf : Primrec₂ f) :
    S C fun w => (eval (c (x w)) (f (x w) (y w))).Dom := by
  let g (v : List.Vector ℕ 3) := (evaln v.head (c v.tail.head)
    (f v.tail.head v.tail.tail.head)).isSome.toNat
  have hp : Primrec g := by
    open Primrec in
      exact (show Primrec Bool.toNat from dom_bool _).comp (option_isSome.comp
        (primrec_evaln.comp (Primrec.pair
          (Primrec.pair vector_head (hc.comp (vector_head.comp vector_tail)))
          (hf.comp (vector_head.comp vector_tail) (vector_head.comp (vector_tail.comp vector_tail))))))
  have hh : S C fun w => ∃ k, ∃ v, v = g (k ::ᵥ x w ::ᵥ y w ::ᵥ nil) ∧ ¬ v = 0 := by
    apply S.en;apply S.en;apply S.and _ Num.last.zero.not.s
    apply graph (Nat.Primrec'.of_prim hp) _ Num.last
    intro i;fin_cases i
    · exact Num.last.up
    · exact hx.up.up
    · exact hy.up.up
  apply hh.iff;intro w
  simp only [g,head_cons,tail_cons,exists_eq_left,Bool.toNat_eq_zero, Bool.not_eq_false,
    Option.isSome_iff_exists,Part.dom_iff_mem,evaln_complete]
  exact exists_comm

def binary : Ctx (ℕ × ℕ × Oracle) where
  k := 3
  a w b := ![ord w.1,ord w.2.1,b]
  A w := w.2.2
  idx := 2
  atB _ _ := rfl

theorem numerical {P : ℕ × ℕ → Prop} (hp : REPred P) :
    ∃ p : BF 3, ∀ e i A, P (e,i) ↔ ∃ b, p.sat (fun _ => True) A ![ord e,ord i,b] := by
  obtain ⟨c,hc⟩ := re_code hp
  have hx : Num binary Prod.fst := ⟨(0 : Fin 3),fun _ _ => rfl⟩
  have hy : Num binary (fun w => w.2.1) := ⟨(1 : Fin 3),fun _ _ => rfl⟩
  obtain ⟨p,hp'⟩ := hx.halts hy (Primrec.const c) (f := fun e i => encode (e,i))
    (Primrec.encode.comp₂ Primrec₂.pair)
  refine ⟨p,fun e i A => ?_⟩
  rw [← hc]
  have h := hp' (e,i,A)
  exact ⟨fun he => by obtain ⟨l,hl⟩ := h.2 he;exact ⟨_,hl l le_rfl⟩,
    by rintro ⟨b,hb⟩;exact h.1 b hb⟩

def L (l : ℕ) := (decode (α := List Bool) l).getD []
def val (l i : ℕ) := ((L l).getD i false).toNat
open Primrec in
theorem prL : Primrec L := option_getD.comp Primrec.decode (Primrec.const [])
open Primrec in
theorem prVal : Primrec₂ val := (show Primrec Bool.toNat from dom_bool _).comp
  ((list_getD false).comp (prL.comp fst) snd)

def entry (l i : ℕ) :=
  kp (kp (ord (Q i)) (kp (ord (N i)) (ord (K i)))) (ord (val l i))
def Log (l σ : ℕ) := ∀ z, B σ z ↔ ∃ i < (L l).length, z = entry l i
def Checks (A : Oracle) (σ : ℕ) :=
  ∀ z, B σ z → ∃ q n k v, z = kp (kp q (kp n k)) v ∧ (v ≠ 0 ↔ atomX A q n k)
def Runs (e σ : ℕ) :=
  ∃ l, Log l σ ∧ (eval (Denumerable.ofNat Code e) (encode (e,L l))).Dom

theorem S.allIn {F : W → ℕ → Prop} (hx : V C x) (h : S C.obj fun w => F w.1 w.2) :
    S C fun w => ∀ i, B (x w) i → F w i := by
  obtain ⟨j,hj⟩ := hx;obtain ⟨p,hp⟩ := h
  refine ⟨.neg (.exIn j (.neg p)),fun w => ?_⟩
  have he (b) : test C (.neg (.exIn j (.neg p))) w b ↔
      ∀ i, B (x w) i → test C.obj p (w,i) b := by
    simp only [test,BF.sat,hj,true_and,not_exists,not_and,not_not];rfl
  constructor
  · exact fun b hb i hi => (hp (w,i)).1 b ((he b).mp hb i hi)
  · intro hh
    let T := (Finset.range (x w)).filter (B (x w))
    choose l hl using fun i : T => (hp (w,i.val)).2 (hh i (Finset.mem_filter.mp i.property).2)
    refine ⟨Finset.univ.sup l,fun _ ht => (he _).mpr fun i hi => ?_⟩
    exact hl ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mem_smaller hi),hi⟩⟩ _
      ((Finset.le_sup (f := l) (Finset.mem_univ _)).trans ht)

/-- Quantify the two coordinates only inside a member of their pair. -/
theorem D.unpack {F : W → ℕ → ℕ → Prop} (hx : V C x)
    (h : D C.obj.obj.obj fun w => F w.1.1.1 w.1.2 w.2) :
    D C fun w => ∃ a b, x w = kp a b ∧ F w a b := by
  have hd : D C fun w => ∃ u, B (x w) u ∧ ∃ a, B u a ∧ ∃ b, B u b ∧
      x w = kp a b ∧ F w a b := by
    apply D.ex hx;apply D.ex V.last;apply D.ex V.last.up
    exact (V.last.up.kpEq V.last hx.up.up.up).and h
  apply hd.iff;intro w
  constructor
  · rintro ⟨_,_,a,_,b,_,he,hf⟩;exact ⟨a,b,he,hf⟩
  · rintro ⟨a,b,he,hf⟩
    refine ⟨duo a b,?_,a,duo_bit.mpr (.inl rfl),b,duo_bit.mpr (.inr rfl),he,hf⟩
    rw [he,kp];exact duo_bit.mpr (.inr rfl)

theorem D.checks (hs : V C z) : D C fun w => Checks (C.A w) (z w) := by
  let P (w : W) (u : ℕ) :=
    ∃ p v, u = kp p v ∧ ∃ q d, p = kp q d ∧ ∃ n k, d = kp n k ∧
      (v ≠ 0 ↔ atomX (C.A w) q n k)
  have h : D C fun w => ∀ u, B (z w) u → P w u := by
    apply D.all hs;unfold P
    apply D.unpack V.last
    apply D.unpack V.last.up
    apply D.unpack V.last
    apply D.iff (P := fun w => (w.1.1.1.1.1.1.2 ≠ 0 → atomX (C.A w.1.1.1.1.1.1.1.1.1.1)
       w.1.1.1.1.2 w.1.2 w.2) ∧
       (atomX (C.A w.1.1.1.1.1.1.1.1.1.1) w.1.1.1.1.2 w.1.2 w.2 → w.1.1.1.1.1.1.2 ≠ 0))
    · apply D.and
      · exact V.last.up.up.up.up.up.up.empty.not.imp (V.last.up.up.up.up.ask V.last.up V.last)
      · exact (V.last.up.up.up.up.ask V.last.up V.last).imp V.last.up.up.up.up.up.up.empty.not
    · exact fun _ => iff_iff_implies_and_implies.symm
  apply h.iff;intro w
  apply forall_congr';intro u;apply forall_congr';intro _
  constructor
  · rintro ⟨_,v,hu,q,_,rfl,n,k,rfl,hv⟩
    exact ⟨q,n,k,v,hu,hv⟩
  · rintro ⟨q,n,k,v,hu,hv⟩
    exact ⟨_,v,hu,q,_,rfl,n,k,rfl,hv⟩

theorem ask_iff (A : Oracle) (i) : atomX A (ord (Q i)) (ord (N i)) (ord (K i)) ↔ A i := by
  constructor
  · rintro ⟨a,hq,hn,hk,ha⟩
    rw [← query_decode a,ord_strict.injective hq,ord_strict.injective hn,
      ord_strict.injective hk,query_decode] at ha
    exact ha
  · exact fun ha => ⟨_,rfl,rfl,rfl,ha⟩

theorem checks_iff {l σ} (hl : Log l σ) (A) :
    Checks A σ ↔ L l = initial A (L l).length := by
  have hv (i) (hi : i < (L l).length) :
      (ord (val l i) ≠ 0 ↔ atomX A (ord (Q i)) (ord (N i)) (ord (K i))) ↔
        (L l)[i] = bit A i := by
    rw [ask_iff];simp [val,List.getD_eq_getElem?_getD,hi,bit]
    cases h : (L l)[i] <;> by_cases ha : A i <;> simp [ord,ha]
  constructor
  · intro h;apply List.ext_getElem
    · simp [initial]
    intro i hi _
    obtain ⟨q,n,k,v,he,ha⟩ := h _ ((hl _).mpr ⟨i,hi,rfl⟩)
    obtain ⟨hb,rfl⟩ := kp_inj he
    obtain ⟨rfl,hc⟩ := kp_inj hb
    obtain ⟨rfl,rfl⟩ := kp_inj hc
    simpa [initial] using (hv i hi).mp ha
  · intro he u hu
    obtain ⟨i,hi,rfl⟩ := (hl u).mp hu
    exact ⟨_,_,_,_,rfl,(hv i hi).mpr (by simpa [initial] using List.getElem_of_eq he hi)⟩

theorem finite_jump (A e) : Jump A e ↔ ∃ σ, Runs e σ ∧ Checks A σ := by
  constructor
  · rintro ⟨m,hm⟩
    let l := encode (initial A m)
    have he : L l = initial A m := by simp [L,l]
    obtain ⟨σ,hσ⟩ := finite_image (L l).length (entry l)
    exact ⟨σ,⟨l,hσ,by rwa [he]⟩,(checks_iff hσ A).mpr (by simp [he,initial])⟩
  · rintro ⟨σ,⟨l,hσ,hh⟩,hc⟩
    refine ⟨(L l).length,?_⟩
    rw [← (checks_iff hσ A).mp hc];exact hh

def raw : Ctx (ℕ × ℕ × Oracle) where
  k := 3
  a w b := ![ord w.1,w.2.1,b]
  A w := w.2.2
  idx := 2
  atB _ _ := rfl

end
end HF14
