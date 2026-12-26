import ErdosGraph3.SchutteRatio

/-!
# A finite certificate valid for every order past a threshold

This gives an integer version of the chain method for problem 902.
The product inequalities are uniform in n. Only the chain length and
the number of midpoint subdivisions enter the certificate checks.
-/

namespace Bounds902
open Product
variable {V : Type*} [Fintype V] {G : V → V → Prop}
  {s n M d c b a t q : ℕ}

theorem Good.scaled_end (T : Good G n) (hd : 0 < d) (hs : s ≤ n)
    (low : Scaled G s d t a) :
    a*(t-1)*2^s ≤ d*Fintype.card V := by
  let h := (a*(t-1)+d-1)/d
  have floor : Level G s h := by
    intro U hu
    have v := low U hu
    unfold h
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, Nat.mul_comm (preds G U).card]
    omega
  have big : a*(t-1) ≤ d*h := by
    have r := Nat.mod_lt (a*(t-1)+d-1) hd
    have z := Nat.div_add_mod (a*(t-1)+d-1) d
    unfold h
    omega
  have count := T.iterate hs floor
  rw [Nat.add_mul,one_mul] at count
  have hp : 0 < 2^s := Nat.pow_pos (by decide)
  have le : h*2^s ≤ Fintype.card V := by omega
  exact (Nat.mul_le_mul_right _ big).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ le)

namespace Uniform

def chain (M d c : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, a::xs => decide (Checked M d c b a) && chain M d c a xs

def last : ℕ → List ℕ → ℕ
  | b, [] => b
  | _, a::xs => last a xs

theorem chain_sound (T : Good G n) (hn : 0 < n) (cap : Fintype.card V ≤ n*2^n)
    (hd : 0 < d) (hc : 0 < c) (ht : 1 ≤ t) (cut : 2*M*c ≤ 2^q) (many : q*c ≤ t)
    (lo : M*(2*t) ≤ n) (hi : n < 2*M*(t+1))
    {xs : List ℕ} (path : chain M d c b xs = true) (he : s+xs.length < n)
    (base : Scaled G (s+xs.length) d t b) : Scaled G s d t (last b xs) := by
  induction xs generalizing b with
  | nil => exact base
  | cons a xs ih =>
    rw [chain, Bool.and_eq_true, decide_eq_true_eq] at path
    rw [List.length_cons,← Nat.add_assoc] at base he
    have up := T.grow hn cap (by omega : s+xs.length < n) path.1 hd hc ht cut many lo hi base
    exact ih path.2 (by omega) up

/-- The target is u/v. The threshold is 2*M*t0. -/
def Setup (M d c q t0 u v k init : ℕ) (xs : List ℕ) : Prop :=
  let required := d*u*2^(xs.length+k)*(2*M)
  let supplied := v*last init xs
  0 < M ∧ 0 < d ∧ 0 < c ∧ 1 ≤ t0 ∧ u ≤ v ∧
  xs.length+k ≤ 2*M*t0 ∧ 2*M*c ≤ 2^q ∧ q*c ≤ t0 ∧
  required ≤ supplied ∧ required*(t0+1) ≤ supplied*(t0-1)

instance (M d c q t0 u v k init : ℕ) (xs : List ℕ) :
    Decidable (Setup M d c q t0 u v k init xs) := by
  unfold Setup
  dsimp only
  infer_instance

private theorem linear {r a t0 t : ℕ} (ht : 1 ≤ t0) (lo : t0 ≤ t)
    (slope : r ≤ a) (start : r*(t0+1) ≤ a*(t0-1)) : r*(t+1) ≤ a*(t-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [show t0+k+1 = t0+1+k by omega, show t0+k-1 = t0-1+k by omega,
    Nat.mul_add r (t0+1) k, Nat.mul_add a (t0-1) k]
  exact Nat.add_le_add start (Nat.mul_le_mul_right _ slope)

theorem bound_from {t0 u v k init : ℕ} {xs : List ℕ}
    (hk : 0 < k)
    (seed : ∀ {V : Type} [Fintype V] {G : V → V → Prop}, Good G n →
      Fintype.card V ≤ n*2^n → ∀ {r t : ℕ}, r+k = n → M*(2*t) ≤ n → Scaled G r d t init)
    (start : Setup M d c q t0 u v k init xs)
    (path : chain M d c init xs = true) (large : 2*M*t0 ≤ n) :
    u*n*2^n ≤ v*f n := by
  obtain ⟨hm,hd,hc,h0,uv,size,cut,many,slope,first⟩ := start
  by_cases cap : f n ≤ n*2^n
  case neg =>
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul uv (le_of_not_ge cap)
  obtain ⟨G,T⟩ := realizes n
  have limited : Fintype.card (Fin (f n)) ≤ n*2^n := by simpa using cap
  let t := n/(2*M)
  let s := n-(xs.length+k)
  let a := last init xs
  have wn : 0 < 2*M := by omega
  have tt : t0 ≤ t := (Nat.le_div_iff_mul_le wn).mpr (by rw [Nat.mul_comm]; exact large)
  have lo : M*(2*t) ≤ n := by rw [show M*(2*t) = 2*M*t by ring]; exact Nat.mul_div_le n _
  have hi : n < 2*M*(t+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have r := Nat.mod_lt n wn
    have eq := Nat.div_add_mod n (2*M)
    unfold t
    omega
  have eps : s+(xs.length+k) = n := Nat.sub_add_cancel (size.trans large)
  have pred : s+xs.length < n := by omega
  have base : Scaled G (s+xs.length) d t init :=
    seed T limited (by omega) lo
  have atLevel := chain_sound T (by omega) limited hd hc (h0.trans tt) cut
    (many.trans tt) lo hi path pred base
  have ge := T.scaled_end hd (show s ≤ n by omega) atLevel
  rw [Fintype.card_fin] at ge
  have good : d*u*2^(xs.length+k)*(2*M)*(t+1) ≤ v*a*(t-1) :=
    linear h0 tt slope first
  have pow : 2^n = 2^s*2^(xs.length+k) := by rw [← pow_add,eps]
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    _ = (d*u*2^(xs.length+k))*n*2^s := by rw [pow]; ring
    _ ≤ (d*u*2^(xs.length+k))*(2*M*(t+1))*2^s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi.le)
    _ = (d*u*2^(xs.length+k)*(2*M)*(t+1))*2^s := by ring
    _ ≤ (v*a*(t-1))*2^s := Nat.mul_le_mul_right _ good
    _ = v*(a*(t-1)*2^s) := by ring
    _ ≤ v*(d*f n) := Nat.mul_le_mul_left _ ge
    _ = _ := by ring

abbrev Initial (M d c q t0 u v : ℕ) (xs : List ℕ) :=
  Setup M d c q t0 u v 1 (2*M*d) xs

theorem bound {t0 u v : ℕ} {xs : List ℕ}
    (start : Initial M d c q t0 u v xs)
    (path : chain M d c (2*M*d) xs = true) (large : 2*M*t0 ≤ n) :
    u*n*2^n ≤ v*f n := by
  refine bound_from (by decide : 0 < 1) ?_ start path large
  intro V _ G T _ s t hs lo U hu
  have count := T.szekeres_base (show s < n by omega) U hu
  calc
    _ = d*(M*(2*(t-1))) := by ring
    _ ≤ d*(M*(2*t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)))
    _ ≤ _ := Nat.mul_le_mul_left _ (lo.trans ((Nat.le_succ _).trans count))

#print axioms bound
end Uniform
end Bounds902
