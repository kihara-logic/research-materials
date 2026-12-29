module
public import NonKTrivial.Complexity
@[expose] public section
namespace NK
open HFSplit Primrec
noncomputable section
open Classical
set_option maxHeartbeats 2000000

open Nat.Partrec Nat.Partrec.Code
/-!
# Existence of the optimal machine fixed in Section 6
Enumerate c.e. graphs. A candidate i codes an input, output and time.
Keep it only if it conflicts with no earlier candidate in its graph.
One can check *all* earlier candidates without a recursive definition
of acceptance. A genuine prefix-free functional graph loses nothing.
A unary header for the graph index costs a constant per simulated machine.
-/
def src (i : ℕ) := i.unpair.1.unpair.1
def dst (i : ℕ) := i.unpair.1.unpair.2
def event (e i : ℕ) := (evaln i.unpair.2 (Denumerable.ofNat Code e)
  (Encodable.encode (src i,dst i))).isSome = true
def compatible (i j : ℕ) :=
  ¬(Pref (src i) (src j) ∨ Pref (src j) (src i)) ∨ (src i = src j ∧ dst i = dst j)
def keep (e i : ℕ) := event e i ∧ ¬ ∃ j < i, event e j ∧ ¬compatible i j

theorem prSrc : Primrec src := fst.comp (unpair.comp (fst.comp unpair))
theorem prDst : Primrec dst := snd.comp (unpair.comp (fst.comp unpair))
theorem prEvent : PrimrecRel event :=
  Primrec.eq.comp (option_isSome.comp (primrec_evaln.comp (Primrec.pair
    (Primrec.pair (snd.comp (unpair.comp snd)) ((Primrec.ofNat Code).comp fst))
    (Primrec.encode.comp (Primrec.pair (prSrc.comp snd) (prDst.comp snd)))))) (Primrec.const true)
theorem prPref : PrimrecRel Pref :=
  (nat_le.comp (prLen.comp fst) (prLen.comp snd)).and
    (Primrec.eq.comp (nat_div.comp (succ.comp snd)
    (prPow.comp (nat_sub.comp (prLen.comp snd) (prLen.comp fst)))) (succ.comp fst))
theorem prCompat : PrimrecRel compatible :=
  ((prPref.comp (prSrc.comp fst) (prSrc.comp snd)).or
    (prPref.comp (prSrc.comp snd) (prSrc.comp fst))).not.or
    ((Primrec.eq.comp (prSrc.comp fst) (prSrc.comp snd)).and
      (Primrec.eq.comp (prDst.comp fst) (prDst.comp snd)))
theorem prKeep : PrimrecRel keep := by
  unfold keep
  apply (prEvent.comp fst snd).and
  apply PrimrecPred.not;apply prExists snd
  exact (prEvent.comp (fst.comp fst) snd).and (prCompat.comp (snd.comp fst) snd).not

theorem agree {e i j} (h : keep e i) (g : keep e j) (hp : Pref (src i) (src j)) :
    src i = src j ∧ dst i = dst j := by
  rcases lt_trichotomy i j with lt|eq|lt
  · have a : compatible j i := by_contra fun n => g.2 ⟨_,lt,h.1,n⟩
    obtain ⟨a,b⟩ := a.resolve_left fun n => n (.inr hp)
    exact ⟨a.symm,b.symm⟩
  · simp [eq]
  · have a : compatible i j := by_contra fun n => h.2 ⟨_,lt,g.1,n⟩
    exact a.resolve_left fun n => n (.inl hp)

def run (p y w : ℕ) := p = header w.unpair.1 (src w.unpair.2) ∧
  y = dst w.unpair.2 ∧ keep w.unpair.1 w.unpair.2
theorem runs {p r y z w u} (a : run p y w) (b : run r z u) (hp : Pref p r) :
    p = r ∧ y = z := by
  obtain ⟨rfl,rfl,h⟩ := a
  obtain ⟨rfl,rfl,g⟩ := b
  obtain ⟨e,pr⟩ := header_pref hp
  rw [e] at h ⊢
  obtain ⟨f,l⟩ := agree h g pr
  exact ⟨congrArg _ f,l⟩
theorem prHeader : Primrec₂ header :=
  nat_add.comp₂ (prPow.comp₂ (nat_add.comp₂ (succ.comp₂ .left) (prLen.comp₂ .right))) .right
def universal : Machine where
  test := run
  pr := by
    have w : Primrec fun a : ℕ × ℕ × ℕ => a.2.2.unpair := unpair.comp (snd.comp snd)
    exact (Primrec.eq.comp fst (prHeader.comp (fst.comp w) (prSrc.comp (snd.comp w)))).and
      ((Primrec.eq.comp (fst.comp snd) (prDst.comp (snd.comp w))).and
        (prKeep.comp (fst.comp w) (snd.comp w)))
  unique := fun h g => (runs h g (by simp [Pref])).2
  pf := fun h g e => (runs h g e).1

def Represents (M : Machine) (e : ℕ) := ∀ p y,
  (eval (Denumerable.ofNat Code e) (Encodable.encode (p,y))).Dom ↔ ∃ t,M.test p y t
theorem indexed (M : Machine) : ∃ e, Represents M e := by
  have h : REPred fun w : ℕ × ℕ => ∃ t,M.test w.1 w.2 t :=
    reExists (p := fun (w : ℕ × ℕ) t => M.test w.1 w.2 t)
      (M.pr.comp (Primrec.pair (fst.comp fst) (Primrec.pair (snd.comp fst) snd)))
  obtain ⟨c,hc⟩ := re_code h
  exact ⟨Encodable.encode c,fun p y => by rw [Denumerable.ofNat_encode]; exact hc (p,y)⟩

theorem honest {e i} {M} (h : Represents M e) (a : event e i) :
    ∃ t,M.test (src i) (dst i) t := by
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp a
  exact (h _ _).mp (Part.dom_iff_mem.mpr ⟨y,evaln_sound hy⟩)
theorem safe {e i} {M} (h : Represents M e) (a : event e i) : keep e i := by
  refine ⟨a,?_⟩
  rintro ⟨j,_,b,bad⟩
  obtain ⟨t,ht⟩ := honest h a
  obtain ⟨u,hu⟩ := honest h b
  apply bad
  by_cases l : Pref (src i) (src j) ∨ Pref (src j) (src i)
  · have eq := l.elim (M.pf ht hu) (fun f => (M.pf hu ht f).symm)
    exact .inr ⟨eq,M.unique (eq ▸ ht : M.test (src j) (dst i) t) hu⟩
  · exact .inl l

theorem optimal : Optimal universal := by
  intro M
  obtain ⟨e,he⟩ := indexed M
  refine ⟨e+1,fun p y t ht => ?_⟩
  obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp ((he p y).mpr ⟨t,ht⟩)
  obtain ⟨l,hl⟩ := evaln_complete.mp hz
  let i := Nat.pair (Nat.pair p y) l
  have a : event e i := by
    unfold event src dst i
    simp only [Nat.unpair_pair]
    exact Option.isSome_iff_exists.mpr ⟨z,hl⟩
  refine ⟨header e p,Nat.pair e i,?_,by rw [header_len];omega⟩
  change run _ _ _
  rw [run,Nat.unpair_pair]
  exact ⟨by simp [src,i],by simp [dst,i],safe he a⟩


/-! The certificate model and ordinary partial recursive machines give
the same graphs. This also permits using literal bounded evaluation
in the exclusion test of Lemma 12. -/
def PrefixCode (c : Code) := ∀ {p r}, (eval c p).Dom → (eval c r).Dom → Pref p r → p = r

def clocked (c : Code) (pf : PrefixCode c) : Machine where
  test p y t := evaln t c p = some y
  pr := Primrec.eq.comp (primrec_evaln.comp (Primrec.pair
    (Primrec.pair (snd.comp snd) (Primrec.const c)) fst)) (option_some.comp (fst.comp snd))
  unique := fun h g => Part.mem_unique (evaln_sound h) (evaln_sound g)
  pf := fun h g => pf (Part.dom_iff_mem.mpr ⟨_,evaln_sound h⟩) (Part.dom_iff_mem.mpr ⟨_,evaln_sound g⟩)

theorem realize (M : Machine) : ∃ c : Code, PrefixCode c ∧
    ∀ p y, y ∈ eval c p ↔ ∃ t, M.test p y t := by
  let f (p w : ℕ) := if M.test p w.unpair.1 w.unpair.2 then some w.unpair.1 else none
  have h : Primrec₂ f :=
    Primrec.ite (M.pr.comp (Primrec.pair fst (unpair.comp snd)))
      (option_some.comp (fst.comp (unpair.comp snd))) (Primrec.const none)
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp
    (Partrec.rfindOpt (f:=f) h.to_comp))
  have sound (p y) (hy : y ∈ eval c p) : ∃ t, M.test p y t := by
    rw [hc] at hy
    obtain ⟨w,hw⟩ := Nat.rfindOpt_spec hy
    simp only [Option.mem_def,f] at hw
    split at hw
    · obtain rfl := Option.some.inj hw
      exact ⟨_,by assumption⟩
    · contradiction
  refine ⟨c,?_⟩
  refine ⟨?_,fun p y => ⟨sound p y,?_⟩⟩
  · intro p r hp hr
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hp
    obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp hr
    obtain ⟨_,a⟩ := sound p y hy
    obtain ⟨_,b⟩ := sound r z hz
    exact M.pf a b
  · rintro ⟨t,ht⟩
    have dom : (eval c p).Dom := by
      rw [hc]
      exact Nat.rfindOpt_dom.mpr ⟨Nat.pair y t,y,by simp [f,ht]⟩
    obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp dom
    obtain ⟨_,a⟩ := sound p z hz
    exact M.unique a ht ▸ hz

theorem clockOptimal : ∃ c : Code, ∃ pf : PrefixCode c, Optimal (clocked c pf) := by
  obtain ⟨c,pf,hc⟩ := realize universal
  refine ⟨c,pf,fun M => ?_⟩
  obtain ⟨b,hb⟩ := optimal M
  refine ⟨b,fun p y t ht => ?_⟩
  obtain ⟨r,u,hr,l⟩ := hb p y t ht
  obtain ⟨s,hs⟩ := evaln_complete.mp ((hc r y).mpr ⟨u,hr⟩)
  exact ⟨r,s,hs,l⟩

