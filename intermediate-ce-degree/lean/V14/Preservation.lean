module
public import V14.Observation

@[expose] public section

/-!
# Lemma 7. Preserving one witness despite negative oracle answers

The input matrix has no position argument. Suppose J_t(e) is true and d is
odd with d ≥ e+c. A change to the stage oracle can destroy a negative answer.
The proof needs two different controls on this risk. Wait until every
current depth-d type has appeared, then take the first success at or after
that point. The wait controls low queries. Lemma 6 converts the first success
into a cut controlling high queries. See `Lemma67.windowAnswer` in
Paper/Parity.lean for the case split, and `lemma7` below for the order
of all choices. The conclusion concerns every u ≥ t satisfying (5).
-/

namespace V14Audit
open HFSplit Paper Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {W : Type} {M : Matrix W} {c e d t : ℕ}

/-- Delaying the search. If θ first holds at p, the observation event
at v is precisely p ≤ v together with success at v. Taking i = p in
the reverse direction uses the absence of i from the height test. -/
theorem delay_iff {θ : Form 0} {p : ℕ} (hp : 0 < p) (atP : θ.holds p)
    (first : ∀ i, 0 < i → θ.holds i → p ≤ i) (v : ℕ) :
    (∃ i, 0 < i ∧ i ≤ v ∧ θ.holds i ∧ J M e v) ↔ p ≤ v ∧ J M e v :=
  ⟨fun ⟨i,hi,hiv,hθ,hJ⟩ => ⟨(first i hi hθ).trans hiv,hJ⟩,
   fun ⟨hpv,hJ⟩ => ⟨p,hp,hpv,atP,hJ⟩⟩

/-- Delay until p by asking for the depth-d type first realized at p.
Since J ignores the position, this costs no numeral for p, even at z=p.
The first successful z then gives the separator (6). -/
theorem firstHitSeparates (h6 : Detect M c) (hed : e+c ≤ d)
    {p z : ℕ} (hp : 0 < p)
    (firstType : ∀ i, 0 < i → typ d p = typ d i → p ≤ i)
    (hit : p ≤ z ∧ J M e z)
    (firstHit : ∀ v, p ≤ v ∧ J M e v → z ≤ v) :
    Separates d z := by
  let θ := Form.scott (size p) d 0 []
  have spec (i) : θ.holds i ↔ typ d p = typ d i := Form.sat_scott rfl rfl
  -- The earliest stage for θ together with J is exactly the minimum over v ≥ p.
  have delay := delay_iff (M := M) (e := e) hp ((spec p).mpr rfl)
    (fun i hi hθ => firstType i hi ((spec i).mp hθ))
  obtain ⟨ψ,hψ,cut⟩ := DepthComparison.boundary (θ := θ) h6 hed
    (Form.depth_scott _ _ _ _) (b := z)
    (fun v h => firstHit v ((delay v).mp h)) ((delay z).mpr hit)
  -- ψ is false through z and true afterwards. It has depth at most d+1.
  intro n hn hnz j hj heq
  have yes := (cut j (by omega)).mpr hj
  exact (not_lt_of_ge hnz) ((cut n hn).mp (((typ_iff hn).mp heq ψ hψ).mpr yes))

/-- The two cases for odd d. By (5) and p ≤ z ≤ t ≤ u, all four stages
have the same type set. Low queries only need this equality. For high
queries the cut makes the answer final as soon as n ≤ z. -/
theorem agreementFromCut {p z u : ℕ} (hd : ∃ l, d = 2*l+1)
    (hpz : p ≤ z) (hzt : z ≤ t) (htu : t ≤ u)
    (hpt : types d p = types d t) (htuTypes : types d t = types d u)
    (cut : Separates d z) : Agree (z/16) (stage z) (stage u) := by
  have hzu := hzt.trans htu
  have htypes : types d z = types d u := by
    apply Finset.Subset.antisymm (types_mono d hzu)
    rw [← htuTypes,← hpt]
    exact types_mono d hpz
  intro x _ hn _
  -- N x < H_z implies N x ≤ z. No bound on the encoded triple is needed.
  exact Lemma67.windowAnswer hd hzu htypes cut (by omega)

/-- Lemma 7 (preservation). Select a single witness before quantifying over u. -/
theorem lemma7 (h6 : Detect M c) (hed : e+c ≤ d) (hd : ∃ l, d = 2*l+1)
    (he : J M e t) :
    ∃ w, works M e t w ∧ ∀ u ≥ t, types d t = types d u → works M e u w := by
  -- Step 1. The last type to arrive has its first occurrence at p.
  have ht : 0 < t := by obtain ⟨_,h,_,_⟩ := he; omega
  obtain ⟨p,hp,hpt,allSeen,firstType⟩ := Lemma67.lastBy (d := d) (a := t) ht rfl
  -- Step 2. z is t_* in the argument. A witness chosen before p could
  -- have been lost to a low-depth change between its discovery and p.
  have ex : ∃ v, p ≤ v ∧ J M e v := ⟨t,hpt,he⟩
  let z := Nat.find ex
  have hit : p ≤ z ∧ J M e z := Nat.find_spec ex
  have hzt : z ≤ t := Nat.find_min' ex ⟨hpt,he⟩
  obtain ⟨w,h64,hP,hw⟩ := hit.2
  have cut := firstHitSeparates h6 hed hp firstType hit (fun _ h => Nat.find_min' ex h)
  -- Step 3. Keep the old height H_z fixed while passing from z to any u.
  have keep (u) (hu : t ≤ u) (same : types d t = types d u) : works M e u w := by
    have answers := agreementFromCut hd hit.1 hzt hu allSeen same cut
    exact ⟨by omega,by omega,(M.locality e w _ hP _ _ answers).mp hw⟩
  -- In particular w is a witness at t, independently of the original witness there.
  exact ⟨w,keep t le_rfl rfl,keep⟩

end
end V14Audit
