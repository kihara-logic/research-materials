import V14
/- Scope of stage tests and dependencies of the depth bound. -/
namespace Review
open HFSplit V14Comparison V14Audit DepthComparison Classical
noncomputable section
set_option maxHeartbeats 1500000

def reindex {m l} (f : Fin m → Fin l) : BF m → BF l
  | .eq a b => .eq (f a) (f b)
  | .mem a b => .mem (f a) (f b)
  | .ask a b c => .ask (f a) (f b) (f c)
  | .neg p => .neg (reindex f p)
  | .conj p q => .conj (reindex f p) (reindex f q)
  | .exIn a p => .exIn (f a) (reindex (Fin.cases 0 fun j => (f j).succ) p)

theorem reindex_sat {m l} (p : BF m) (D A) (f : Fin m → Fin l)
    (u : Fin m → ℕ) (v : Fin l → ℕ)
    (h : ∀ j, occursAt p j → u j = v (f j)) :
    p.sat D A u ↔ (reindex f p).sat D A v := by
  induction p generalizing l with
  | eq a b | mem a b =>
    simp only [occursAt] at h
    simp only [reindex,BF.sat,h a (.inl rfl),h b (.inr rfl)]
  | ask a b c =>
    simp only [occursAt] at h
    simp only [reindex,BF.sat,h a (.inl rfl),h b (.inr (.inl rfl)),h c (.inr (.inr rfl))]
  | neg p ih => exact not_congr (ih f u v h)
  | conj p q ih jh =>
    exact and_congr (ih f u v fun j hj => h j (.inl hj)) (jh f u v fun j hj => h j (.inr hj))
  | exIn a p ih =>
    simp only [reindex,BF.sat,h a (.inl rfl)]
    apply exists_congr;intro z
    apply and_congr_right;intro _
    apply and_congr_right;intro _
    apply ih
    intro j hj
    cases j using Fin.cases with
    | zero => rfl
    | succ j => simpa using h j (.inr hj)

/-- Delete the unused i-slot. Free occurrences of the other variables stay in place. -/
def deleteI {n} (p : BF (n+2)) : BF (n+1) :=
  reindex (Fin.cases 0 (Fin.cases 0 Fin.succ)) p

theorem dummy_iff {n} (p : BF (n+2)) (hp : ¬occursAt p (Fin.succ 0)) (e i t) :
    J2 p e i t ↔ i < t/16 ∧ J (semantic (deleteI p)) e t := by
  have hs (w : Fin n → ℕ) :
      p.sat (fun _ => True) (stage t) (env2 e i w) ↔
        (deleteI p).sat (fun _ => True) (stage t) (env e w) := by
    unfold deleteI
    apply reindex_sat
    intro j hj
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with
      | zero => exact (hp hj).elim
      | succ j => simp [env2,env]
  constructor
  · rintro ⟨ht,w,hw,h⟩
    refine ⟨ord_mem.mp (hw (Fin.succ 0)),w,ht,height_iff.mpr ?_,(hs w).mp h⟩
    intro j
    cases j using Fin.cases with
    | zero => exact hw 0
    | succ j => simpa [env,env2] using hw j.succ.succ
  · rintro ⟨hi,w,ht,hw,h⟩
    have hv := height_iff.mp (show height e w ≤ t/16 from hw)
    refine ⟨ht,w,?_,(hs w).mpr h⟩
    intro j
    cases j using Fin.cases with
    | zero => exact hv 0
    | succ j => cases j using Fin.cases with
      | zero => exact ord_lt hi
      | succ j => simpa [env2,env] using hv j.succ

/-- Equivalent implementations of the inspection components can have different costs. -/
def pad : ℕ → Form 6 → Form 6
  | 0,f => f
  | n+1,f => .ex (FO.ren Fin.succ (pad n f))

theorem pad_spec (s) (hs : 0 < s) (n) (f : Form 6) (a) :
    (pad n f).sat (size s) a ↔ f.sat (size s) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have aux (x) : (FO.ren Fin.succ (pad n f)).sat (size s) (x::a) ↔
        f.sat (size s) a :=
      (FO.ren_sat Fin.succ (pad n f) (a := a) (b := x::a) (size s) (fun _ => List.getD_cons_succ)).trans ih
    exact ⟨fun ⟨x,_,h⟩ => (aux x).mp h,fun h => ⟨0,size_pos hs,(aux 0).mpr h⟩⟩

theorem depth_pad (n) (f : Form 6) : (pad n f).depth = f.depth + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad,Form.depth,ren_depth,ih];omega

theorem costs_unbounded (b) : ∃ L : Library,
    (∀ n (p : BF (n+1)), b < L.c1 p ∧ Detect (semantic p) (L.c1 p)) ∧
    (∀ n (p : BF (n+2)), b < L.c2 p ∧ OneMore (J2 p) (L.c2 p)) := by
  obtain ⟨K⟩ := library
  have hg : Guard (pad b K.guard) := by
    intro s hs e he U hu d hd x hx h hh y hy
    exact (pad_spec s hs _ _ _).trans (K.base s hs e he U hu d hd x hx h hh y hy)
  let L : Library := { K with guard := pad b K.guard, base := hg }
  have ht : b ≤ L.guard.depth := by change b ≤ (pad b K.guard).depth;rw [depth_pad];omega
  refine ⟨L,fun n p => ⟨?_,L.lemma6a p⟩,fun n p => ⟨?_,L.lemma6b p⟩⟩
  · rw [c1_depth,constantFor];omega
  · rw [c2_depth,constantFor];omega

theorem no_hit {E c e r} (h : OneMore E c) (hr : e+c ≤ r) (θ : Form 0)
    (hd : θ.depth ≤ r) (hn : ¬∃ t i, 0 < i ∧ i ≤ t ∧ θ.holds i ∧ E e i t) :
    ∃ ψ : Form 0, ψ.depth ≤ r+1 ∧ ∀ s, 0 < s → ¬ ψ.holds s := by
  obtain ⟨ψ,hψ,hh⟩ := h _ _ hr θ hd
  refine ⟨ψ,hψ,fun s hs hp => ?_⟩
  obtain ⟨t,_,ht⟩ := (hh _ hs).mp hp
  exact hn ⟨t,ht⟩

theorem theory_bound (r) : ∃ T : Finset (Set (Form 0)),
    T.card ≤ tower (2*r^2) (r+1) ∧ ∀ S, S ∈ T ↔ ∃ i, 0 < i ∧ theory r i = S := by
  obtain ⟨h,hmem,_⟩ := lemma4_bound r
  refine ⟨(allTypes r).image (V14Comparison.realize r),Finset.card_image_le.trans h,?_⟩
  intro S
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (Finset.mem_filter.mp hc).2
    exact ⟨_,hi,(realize_typ hi).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,hmem _ hi,realize_typ hi⟩

theorem example_scott :
    (Form.scott (size 2) 2 0 []).holds 3 ∧ ¬ Nonempty (Fin (size 2) ≃ Fin (size 3)) := by
  constructor
  · exact (Form.sat_scott rfl rfl).mpr ((typ_iff (by decide : 0 < 2)).mpr Example.equal2)
  · rintro ⟨e⟩
    have h := Fintype.card_congr e
    simp only [Fintype.card_fin] at h
    exact (level_strict (show 2*2 < 2*3 by decide)).ne h

#print axioms reindex_sat
#print axioms dummy_iff
#print axioms pad_spec
#print axioms depth_pad
#print axioms costs_unbounded
#print axioms no_hit
#print axioms theory_bound
#print axioms example_scott
end
end Review
