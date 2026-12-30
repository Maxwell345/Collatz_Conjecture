import Renewal

/-!
# Stopped tiles and actual ordinary time, §3
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.

Every admissible packet gives one cylinder and the packets partition
the waiting set. A duration r counts the ordinary steps still needed
after the initial odd input, hence the subtraction of h+1.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def Reads (w : Word) (x : ℕ) : Prop := bits w.length x = w
def Run (h x : ℕ) : Prop := Reads (leadingZeros h ++ [true]) x

lemma reads_cons (b : Bool) (u : Word) (x : ℕ) :
    Reads (b::u) x ↔ bit x = b ∧ Reads u (T x) := by
  simp only [Reads,List.length_cons,bits,List.cons.injEq]

@[simp] lemma run_zero (x : ℕ) : Run 0 x ↔ bit x = true := by
  simp [Run,leadingZeros,Reads,bits]

lemma run_succ (h x : ℕ) : Run (h+1) x ↔ bit x = false ∧ Run h (C x) := by
  rw [Run,show leadingZeros (h+1) = false :: leadingZeros h from List.replicate_succ,
    List.cons_append,reads_cons]
  constructor
  · rintro ⟨hb,hu⟩
    exact ⟨hb,by rw [(when_zero hb).2.2]; exact hu⟩
  · rintro ⟨hb,hu⟩
    rw [(when_zero hb).2.2] at hu
    exact ⟨hb,hu⟩

lemma run_unique {h g x : ℕ} (hh : Run h x) (hg : Run g x) : h = g := by
  induction h generalizing g x with
  | zero =>
    have hb := (run_zero x).mp hh
    cases g with
    | zero => rfl
    | succ g => have he := ((run_succ _ _).mp hg).1; simp [hb] at he
  | succ h ih =>
    obtain ⟨hb,hr⟩ := (run_succ _ _).mp hh
    cases g with
    | zero => simp [hb] at hg
    | succ g => exact congrArg Nat.succ (ih hr ((run_succ _ _).mp hg).2)

lemma run_odd {h x : ℕ} (hr : Run h x) : bit (C^[h] x) = true := by
  induction h generalizing x with
  | zero => exact (run_zero x).mp hr
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((run_succ _ _).mp hr).2

lemma run_factor {h x : ℕ} (hr : Run h x) : x = 2^h * C^[h] x := by
  induction h generalizing x with
  | zero => simp
  | succ h ih =>
    obtain ⟨hb,hr⟩ := (run_succ _ _).mp hr
    have he : 2*C x = x := by rw [(when_zero hb).2.2, (when_zero hb).2.1]
    rw [Function.iterate_succ_apply,pow_succ',mul_assoc,← ih hr,he]

lemma run_valuation {h x : ℕ} (hr : Run h x) : 2^h ∣ x ∧ ¬ 2^(h+1) ∣ x := by
  refine ⟨⟨C^[h] x,run_factor hr⟩,?_⟩
  intro hd
  have hodd := (when_one (run_odd hr)).1
  rw [run_factor hr,pow_succ] at hd
  exact hodd (Nat.mod_eq_zero_of_dvd
    ((Nat.mul_dvd_mul_iff_left (show 0 < (2:ℕ)^h by positivity)).mp hd))

lemma run_bounded {m x : ℕ} (hn : ¬ (2^(m+1) ∣ x)) : ∃ h ≤ m, Run h x := by
  induction m generalizing x with
  | zero =>
    have he : x % 2 ≠ 0 := fun h => hn (by simpa using Nat.dvd_of_mod_eq_zero h)
    exact ⟨0,le_rfl,(run_zero x).mpr (by simp [bit,he])⟩
  | succ m ih =>
    cases hb : bit x with
    | true => exact ⟨0,Nat.zero_le _,(run_zero x).mpr hb⟩
    | false =>
      have hd : ¬ 2^(m+1) ∣ C x := by
        intro hd
        have e := mul_dvd_mul_left 2 hd
        rw [(when_zero hb).2.2, (when_zero hb).2.1, ← pow_succ'] at e
        exact hn e
      obtain ⟨h,hl,hr⟩ := ih hd
      exact ⟨h+1,by omega,(run_succ _ _).mpr ⟨hb,hr⟩⟩

lemma run_safe {h m x : ℕ} (hr : Run h x) (hm : h ≤ m) : ¬ 2^(m+1) ∣ x :=
  fun hd => (run_valuation hr).2 (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd)

lemma reads_leading (h x : ℕ) (u : Word) :
    Reads (leadingZeros h ++ (true::u)) x ↔ Run h x ∧ Reads (true::u) (C^[h] x) := by
  induction h generalizing x with
  | zero =>
    change Reads (true::u) x ↔ Run 0 x ∧ Reads (true::u) x
    rw [run_zero,reads_cons]
    tauto
  | succ h ih =>
    rw [show leadingZeros (h+1) = false :: leadingZeros h from List.replicate_succ,
      List.cons_append, reads_cons, ih, run_succ, Function.iterate_succ_apply]
    cases hb : bit x with
    | false => rw [(when_zero hb).2.2]; tauto
    | true => simp

lemma waiting_step (k t x : ℕ) :
    Waiting k (t+1) x ↔ ¬ 2^k ∣ x ∧ Waiting k t (C x) := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro j hj
    have h' := h (j+1) (by omega)
    rw [Function.iterate_succ_apply] at h'
    exact h'
  · rintro ⟨hx,h⟩ j hj
    cases j with
    | zero => exact hx
    | succ j => rw [Function.iterate_succ_apply]; exact h j (by omega)

@[simp] lemma waiting_zero (k x : ℕ) : Waiting k 0 x := by
  intro j hj
  omega

lemma waiting_run {h m x : ℕ} (hr : Run h x) (hm : h ≤ m) (t : ℕ) :
    Waiting (m+1) t x ↔ Waiting (m+1) (t-h) (C^[h] x) := by
  induction h generalizing x t with
  | zero => simp
  | succ h ih =>
    cases t with
    | zero => simp
    | succ t =>
      have h' := ((run_succ _ _).mp hr).2
      rw [waiting_step, and_iff_right (run_safe hr hm), Function.iterate_succ_apply,
        Nat.succ_sub_succ_eq_sub]
      exact ih h' (by omega) t

lemma waiting_odd {m x : ℕ} (hx : bit x = true) (t : ℕ) :
    Waiting (m+1) (t+1) x ↔ Waiting (m+1) t (C x) := by
  rw [waiting_step, and_iff_right (run_safe ((run_zero x).mpr hx) (Nat.zero_le m))]

lemma waiting_round {m x : ℕ} (hx : bit x = true) (t : ℕ) :
    Waiting (m+1) t x ↔ Waiting (m+1) (t-1+1) x := by
  cases t with
  | zero => simp [waiting_odd hx]
  | succ t => simp

/-! ## Unique coding by a leading run followed by complete tiles -/

def ReadsTiles (v : Tiles) (x : ℕ) : Prop := Reads (tileWord v ++ [true]) x

@[simp] lemma readsTiles_nil (x : ℕ) : ReadsTiles [] x ↔ bit x = true := by
  simp [ReadsTiles,tileWord,Reads,bits]

lemma tile_head (v : Tiles) : ∃ u : Word, tileWord v ++ [true] = true::u := by
  cases v with
  | nil => exact ⟨[],rfl⟩
  | cons a v => exact ⟨(leadingZeros (a-1) ++ tileWord v) ++ [true],rfl⟩

lemma reads_cylinder (h x : ℕ) (v : Tiles) :
    Reads (cylinderCode h (tileWord v)) x ↔ Run h x ∧ ReadsTiles v (C^[h] x) := by
  obtain ⟨u,hu⟩ := tile_head v
  unfold cylinderCode ReadsTiles
  rw [List.append_assoc,hu,reads_leading]

lemma odd_C_even {x : ℕ} (hx : bit x = true) : bit (C x) = false := by
  have h := (when_one hx).1
  rw [(when_one hx).2.2]
  have he : (3*x+1)%2 = 0 := by omega
  simp [bit,he]

lemma readsTiles_cons {a : ℕ} (ha : 0 < a) (v : Tiles) (x : ℕ) :
    ReadsTiles (a::v) x ↔ bit x = true ∧ Run a (C x) ∧
      ReadsTiles v (C^[a] (C x)) := by
  cases a with
  | zero => omega
  | succ i =>
    have he : tileWord ((i+1)::v) ++ [true] =
        true :: cylinderCode i (tileWord v) := by
      simp [tileWord,needle,cylinderCode,leadingZeros]
    rw [ReadsTiles,he,reads_cons,reads_cylinder,run_succ,Function.iterate_succ_apply]
    cases hb : bit x with
    | false => simp
    | true =>
      have hc : C (C x) = T x := by
        have ht := clocks x
        rw [hb] at ht
        exact ht
      rw [odd_C_even hb,hc]
      tauto

lemma odd_packet_iff (m r x : ℕ) (hx : bit x = true) :
    Waiting (m+1) (r+1) x ↔ ∃ v ∈ paths m r, ReadsTiles v x := by
  induction r using Nat.strong_induction_on generalizing x with
  | h r ih =>
    by_cases hr : r = 0
    · simp [hr,waiting_odd hx,hx]
    have hpos : 0 < r := Nat.pos_of_ne_zero hr
    rw [waiting_odd hx]
    constructor
    · intro hw
      obtain ⟨a,ha,hu⟩ := run_bounded (m:=m) (x:=C x) (hw 0 hpos)
      have ha' : 0 < a := by
        by_contra! hz
        have hh := (run_zero (C x)).mp (show Run 0 (C x) by
          rw [show 0 = a by omega]; exact hu)
        rw [odd_C_even hx] at hh
        contradiction
      have he := run_odd hu
      have hnext := (waiting_round he (r-a)).mp ((waiting_run hu ha r).mp hw)
      rw [show r-a-1 = r-(a+1) by omega] at hnext
      obtain ⟨v,hv,he'⟩ := (ih (r-(a+1)) (by omega) _ he).mp hnext
      exact ⟨a::v,path_cons_iff.mpr ⟨hpos,ha',ha,hv⟩,
        (readsTiles_cons ha' v x).mpr ⟨hx,hu,he'⟩⟩
    · rintro ⟨v,hv,hread⟩
      rcases path_cases hv with ⟨he,_⟩|⟨a,v,_,ha,hm,hv,rfl⟩
      · contradiction
      obtain ⟨_,hu,hv'⟩ := (readsTiles_cons ha v x).mp hread
      have he := run_odd hu
      apply (waiting_run hu hm r).mpr
      apply (waiting_round he (r-a)).mpr
      rw [show r-a-1 = r-(a+1) by omega]
      exact (ih (r-(a+1)) (by omega) _ he).mpr ⟨v,hv,hv'⟩

lemma odd_packet_unique {m r x : ℕ} {u v : Tiles}
    (hu : u ∈ paths m r) (hv : v ∈ paths m r)
    (h₁ : ReadsTiles u x) (h₂ : ReadsTiles v x) : u = v := by
  induction u generalizing v r x with
  | nil =>
    have hr := (path_nil_iff _ _).mp hu
    subst r
    have : v = [] := by simpa using hv
    exact this.symm
  | cons a u ih =>
    obtain ⟨hr,ha,_,hu⟩ := path_cons_iff.mp hu
    cases v with
    | nil => have := (path_nil_iff _ _).mp hv; omega
    | cons b v =>
      obtain ⟨_,hb,_,hv⟩ := path_cons_iff.mp hv
      obtain ⟨_,hu',h₁'⟩ := (readsTiles_cons ha u x).mp h₁
      obtain ⟨_,hv',h₂'⟩ := (readsTiles_cons hb v x).mp h₂
      have he := run_unique hu' hv'
      subst b
      exact congrArg (List.cons a) (ih hu hv h₁' h₂')

abbrev Packet := ℕ × Tiles

def packets (m t : ℕ) : Finset Packet :=
  (Finset.range (m+1)).biUnion fun h =>
    (paths m (t-(h+1))).image fun v => (h,v)

def packetWord (z : Packet) := cylinderCode z.1 (tileWord z.2)

lemma mem_packets {m t h : ℕ} {v : Tiles} :
    (h,v) ∈ packets m t ↔ h ≤ m ∧ v ∈ paths m (t-(h+1)) := by
  constructor
  · intro hz
    obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hv
    change (j,u) = (h,v) at he
    cases he
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hj),hu⟩
  · rintro ⟨hh,hv⟩
    exact Finset.mem_biUnion.mpr ⟨h,Finset.mem_range.mpr (Nat.lt_succ_of_le hh),
      Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩

lemma packet_unique {m t x : ℕ} {z z' : Packet}
    (hz : z ∈ packets m t) (hz' : z' ∈ packets m t)
    (he : Reads (packetWord z) x) (he' : Reads (packetWord z') x) : z = z' := by
  rcases z with ⟨h,v⟩
  rcases z' with ⟨g,u⟩
  obtain ⟨hh,hv⟩ := (reads_cylinder h x v).mp he
  obtain ⟨hg,hu⟩ := (reads_cylinder g x u).mp he'
  have hhg := run_unique hh hg
  subst g
  have e := odd_packet_unique (mem_packets.mp hz).2 (mem_packets.mp hz').2 hv hu
  rw [e]

theorem waiting_code (m t x : ℕ) (ht : 0 < t) :
    Waiting (m+1) t x ↔ ∃ z ∈ packets m t, Reads (packetWord z) x := by
  constructor
  · intro hw
    obtain ⟨h,hm,hr⟩ := run_bounded (m:=m) (x:=x) (hw 0 ht)
    have he := run_odd hr
    have hs := (waiting_round he (t-h)).mp ((waiting_run hr hm t).mp hw)
    rw [show t-h-1 = t-(h+1) by omega] at hs
    obtain ⟨v,hv,hread⟩ := (odd_packet_iff _ _ _ he).mp hs
    exact ⟨(h,v),mem_packets.mpr ⟨hm,hv⟩,(reads_cylinder h x v).mpr ⟨hr,hread⟩⟩
  · rintro ⟨⟨h,v⟩,hz,he⟩
    obtain ⟨hm,hv⟩ := mem_packets.mp hz
    obtain ⟨hr,hread⟩ := (reads_cylinder h x v).mp he
    apply (waiting_run hr hm t).mpr
    apply (waiting_round (run_odd hr) (t-h)).mpr
    rw [show t-h-1 = t-(h+1) by omega]
    exact (odd_packet_iff _ _ _ (run_odd hr)).mpr ⟨v,hv,hread⟩

/-! ## Exact finite disintegration and its rounding error -/

def packetStarts (a X : ℕ) (z : Packet) : Finset ℕ :=
  fiber a X (packetWord z).length (packetWord z)

def selected (a X : ℕ) (E : Finset Packet) : Finset ℕ := E.biUnion (packetStarts a X)
def packetMass (z : Packet) := fair (packetWord z).length
def refMass (E : Finset Packet) : ℝ := ∑ z ∈ E, packetMass z

lemma mem_packetStarts {a X x : ℕ} {z : Packet} :
    x ∈ packetStarts a X z ↔ x ∈ interval a X ∧ Reads (packetWord z) x :=
  mem_fiber

theorem packets_partition (a X m t : ℕ) (ht : 0 < t) :
    waitingSet a X t (m+1) = selected a X (packets m t) := by
  ext x
  rw [waitingSet, Finset.mem_filter, waiting_code _ _ _ ht, selected, Finset.mem_biUnion]
  constructor
  · rintro ⟨hx,z,hz,hr⟩
    exact ⟨z,hz,mem_packetStarts.mpr ⟨hx,hr⟩⟩
  · rintro ⟨z,hz,hr⟩
    obtain ⟨hx,he⟩ := mem_packetStarts.mp hr
    exact ⟨hx,z,hz,he⟩

lemma selected_card (a X : ℕ) {m t : ℕ} {E : Finset Packet} (hE : E ⊆ packets m t) :
    (selected a X E).card = ∑ z ∈ E, (packetStarts a X z).card := by
  apply Finset.card_biUnion
  intro z hz u hu hne
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  exact hne (packet_unique (hE hz) (hE hu) (mem_packetStarts.mp hx).2
    (mem_packetStarts.mp hx').2)

lemma sum_packets (m t : ℕ) (f : Packet → ℝ) :
    (∑ z ∈ packets m t, f z) =
      ∑ h ∈ Finset.range (m+1), ∑ v ∈ paths m (t-(h+1)), f (h,v) := by
  have hd : Set.PairwiseDisjoint (↑(Finset.range (m+1)) : Set ℕ)
      (fun h => (paths m (t-(h+1))).image (fun v => (h,v))) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hi
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hj
    exact hij (congrArg Prod.fst (hu.trans hv.symm))
  rw [packets,Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl ?_
  intro h _
  have hinj : Function.Injective (fun v : Tiles => (h,v)) :=
    fun _ _ he => congrArg Prod.snd he
  rw [Finset.sum_image hinj.injOn]

lemma packet_length {h m t : ℕ} {v : Tiles} (hz : (h,v) ∈ packets m t) :
    (packetWord (h,v)).length = h+v.sum+1 := by
  change (cylinderCode h (tileWord v)).length = _
  rw [cylinder_length,(path_stats (mem_packets.mp hz).2).1]

lemma packet_mass {h m t : ℕ} {v : Tiles} (hz : (h,v) ∈ packets m t) :
    packetMass (h,v) = fair (h+1)*fair v.sum := by
  rw [packetMass,packet_length hz,show h+v.sum+1 = h+1+v.sum by omega]
  simp only [fair,pow_add]

/-- Summing the fair-bit masses gives exactly b_m(t), including the
    endpoint condition, even when the path of complete tiles is empty. -/
theorem packet_reference (m t : ℕ) : refMass (packets m t) = waitingMass m t := by
  rw [refMass, sum_packets, waitingMass]
  refine Finset.sum_congr rfl ?_
  intro h hh
  rw [renewal,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v hv
  exact packet_mass (m:=m) (t:=t)
    (mem_packets.mpr ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hh),hv⟩)

lemma packet_rounding (a X : ℕ) (z : Packet) :
    |((packetStarts a X z).card:ℝ) - X*packetMass z| ≤ 1 := by
  rw [packetMass, fair, div_pow, one_pow, mul_one_div]
  exact fiber_discrepancy a X _ (w:=packetWord z) rfl

theorem event_rounding (a X : ℕ) {m t : ℕ} {E : Finset Packet} (hE : E ⊆ packets m t) :
    |((selected a X E).card:ℝ) - X*refMass E| ≤ (E.card:ℝ) := by
  rw [selected_card a X hE, Nat.cast_sum, refMass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z ∈ E, |((packetStarts a X z).card:ℝ) - X*packetMass z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ E, (1:ℝ) := Finset.sum_le_sum fun z _ => packet_rounding a X z
    _ = _ := by simp

theorem B_rounding (a X m t : ℕ) (ht : 0 < t) :
    |(B a X t (m+1):ℝ) - X*waitingMass m t| ≤ ((packets m t).card:ℝ) := by
  rw [B,packets_partition _ _ _ _ ht,← packet_reference]
  exact event_rounding a X (Finset.Subset.refl _)

lemma packet_cylinder_size {h m t : ℕ} {v : Tiles} (hz : (h,v) ∈ packets m t)
    (ht : m < t) :
    (packetWord (h,v)).length + v.length ≤ t+m ∧
    t-1 ≤ h + duration v ∧ h + duration v ≤ t-1+m := by
  obtain ⟨hh,hv⟩ := mem_packets.mp hz
  obtain ⟨_,_,hl,hu,_⟩ := path_stats hv
  rw [packet_length hz]
  unfold duration at *
  omega

/-- Explicit class-by-class estimate, valid for all events, without
    appealing to any asymptotic transfer theorem. -/
lemma packet_small_relative (a X : ℕ) {z : Packet} {δ : ℝ}
    (hδ : (2:ℝ)^(packetWord z).length ≤ δ*X) :
    |((packetStarts a X z).card:ℝ) - X*packetMass z| ≤ δ*X*packetMass z := by
  refine (packet_rounding a X z).trans ?_
  rw [packetMass,fair, div_pow,one_pow, mul_one_div]
  exact (one_le_div (by positivity)).mpr hδ

end Hailstone
end
