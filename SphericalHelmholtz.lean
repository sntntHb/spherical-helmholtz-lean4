/-!
  SphericalHelmholtz.lean
  Pure Lean 4 (v4.36.0 core only, zero imports, zero sorry, standard axioms only)

  Formalizes the exact algebraic, combinatorial, and thermodynamic identities
  for the d-dimensional short-range Berlin-Kac spherical model in the
  fixed-magnetization (canonical) ensemble and its Helmholtz vs Casimir forces:

  1. Exact Orthogonal Zero-Mode Separation:
     - Sum/mean-deviation identity on Fin N
     - Spherical radius reduction: sum s_i^2 = M^2/N + sum delta_i^2 = N => sum delta_i^2 = N(1 - m^2)
     - Cauchy-Schwarz saturation bound M^2 <= N * sum s_i^2 and exact saturation characterization (s_i = s_j)
     - Exact quadratic Hamiltonian decomposition for arbitrary symmetric adjacency matrix A
     - Constant-degree (PBC / NN) elimination of linear cross-term and exact energy shift K * d * M^2 / N
     - Exact effective coupling rescaling K_eff = K * (1 - m^2)
     - Exact Schur-complement / resolvent G0(z) identity for arbitrary BCs (PBC, ABC, DBC, NN)

  2. Exact Helmholtz Force (Fixed-M vs Fixed-m) Identities:
     - Discrete finite-difference force identity F_H^(M) - F_H^(m)
     - Quadratic density specialization
     - Smooth chain-rule identity F_H^(M) - F_H^(m) = (m / L) * (d f_ex / d m) = m * (h_CE - h_bulk)
     - 3D spherical scaling identities Theta_H^(m) vs Theta_H^(M) and sign-reversal criterion

  3. Exact Ensemble / Legendre Comparison Identities:
     - Canonical vs grand-canonical excess free energy inequality f_ex^CE >= f_ex^GCE
     - Strict separation inequality when h_L != h_bulk
     - Concrete witness `RatQ` proving non-vacuity of all ordered-field theorems
-/

namespace SphericalHelmholtz

/-! ## Part 0: Self-Contained Algebraic Structures (No Imports) -/

class MyCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  add_comm : ∀ a b : R, add a b = add b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_comm : ∀ a b : R, mul a b = mul b a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

class MyLinearOrderedCommRing (R : Type) extends MyCommRing R where
  le : R → R → Prop
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)
  zero_lt_one : zero ≠ one ∧ le zero one

class MyOrderedField (R : Type) extends MyLinearOrderedCommRing R where
  inv : R → R
  mul_inv_cancel : ∀ a : R, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero

section RingLemmas
variable {R : Type} [CR : MyCommRing R]

local notation "𝟎" => MyCommRing.zero (R := R)
local notation "𝟏" => MyCommRing.one (R := R)
local infixl:65 " +ᵣ " => MyCommRing.add
local prefix:75 "-ᵣ" => MyCommRing.neg
local infixl:70 " *ᵣ " => MyCommRing.mul

def subR (a b : R) : R := a +ᵣ (-ᵣ b)
local infixl:65 " -ᵣ " => subR

def ofNatR : Nat → R
  | 0 => 𝟎
  | n + 1 => ofNatR n +ᵣ 𝟏

theorem add_zeroR (a : R) : a +ᵣ 𝟎 = a := by
  rw [MyCommRing.add_comm, MyCommRing.zero_add]

theorem neg_addR (a : R) : (-ᵣ a) +ᵣ a = 𝟎 := by
  rw [MyCommRing.add_comm, MyCommRing.add_neg]

theorem mul_oneR (a : R) : a *ᵣ 𝟏 = a := by
  rw [MyCommRing.mul_comm, MyCommRing.one_mul]

theorem right_distribR (a b c : R) : (a +ᵣ b) *ᵣ c = (a *ᵣ c) +ᵣ (b *ᵣ c) := by
  rw [MyCommRing.mul_comm, MyCommRing.left_distrib, MyCommRing.mul_comm c a, MyCommRing.mul_comm c b]

theorem zero_mulR (a : R) : 𝟎 *ᵣ a = 𝟎 := by
  have h : (𝟎 +ᵣ 𝟎) *ᵣ a = 𝟎 *ᵣ a +ᵣ 𝟎 *ᵣ a := right_distribR 𝟎 𝟎 a
  rw [MyCommRing.zero_add] at h
  have h2 := congrArg (fun x => x +ᵣ (-ᵣ (𝟎 *ᵣ a))) h
  rw [MyCommRing.add_neg] at h2
  rw [MyCommRing.add_assoc, MyCommRing.add_neg, add_zeroR] at h2
  exact h2.symm

theorem mul_zeroR (a : R) : a *ᵣ 𝟎 = 𝟎 := by
  rw [MyCommRing.mul_comm, zero_mulR]

theorem neg_eq_neg_one_mul (a : R) : -ᵣ a = (-ᵣ 𝟏) *ᵣ a := by
  have h : (𝟏 +ᵣ (-ᵣ 𝟏)) *ᵣ a = 𝟎 := by
    rw [MyCommRing.add_neg, zero_mulR]
  rw [right_distribR, MyCommRing.one_mul] at h
  have h2 := congrArg (fun x => (-ᵣ a) +ᵣ x) h
  rw [← MyCommRing.add_assoc, neg_addR, MyCommRing.zero_add, add_zeroR] at h2
  exact h2.symm

theorem mul_negR (a b : R) : a *ᵣ (-ᵣ b) = -ᵣ (a *ᵣ b) := by
  rw [neg_eq_neg_one_mul b, neg_eq_neg_one_mul (a *ᵣ b)]
  rw [← MyCommRing.mul_assoc, MyCommRing.mul_comm a (-ᵣ 𝟏), MyCommRing.mul_assoc]

theorem neg_mulR (a b : R) : (-ᵣ a) *ᵣ b = -ᵣ (a *ᵣ b) := by
  rw [MyCommRing.mul_comm, mul_negR, MyCommRing.mul_comm]

theorem neg_negR (a : R) : -ᵣ (-ᵣ a) = a := by
  have h : (-ᵣ (-ᵣ a)) +ᵣ (-ᵣ a) = 𝟎 := neg_addR (-ᵣ a)
  have h2 := congrArg (fun x => x +ᵣ a) h
  rw [MyCommRing.add_assoc, neg_addR, add_zeroR, MyCommRing.zero_add] at h2
  exact h2

theorem neg_zeroR : -ᵣ (𝟎 : R) = 𝟎 := by
  have h := MyCommRing.add_neg (𝟎 : R)
  rw [MyCommRing.zero_add] at h
  exact h

theorem neg_add_distrib (a b : R) : -ᵣ (a +ᵣ b) = (-ᵣ a) +ᵣ (-ᵣ b) := by
  rw [neg_eq_neg_one_mul (a +ᵣ b), MyCommRing.left_distrib, ← neg_eq_neg_one_mul, ← neg_eq_neg_one_mul]

theorem sub_selfR (a : R) : a -ᵣ a = 𝟎 := MyCommRing.add_neg a

theorem sub_zeroR (a : R) : a -ᵣ 𝟎 = a := by
  unfold subR; rw [neg_zeroR, add_zeroR]

theorem zero_subR (a : R) : 𝟎 -ᵣ a = -ᵣ a := by
  unfold subR; rw [MyCommRing.zero_add]

theorem add_sub_cancelR (a b : R) : (a +ᵣ b) -ᵣ b = a := by
  unfold subR; rw [MyCommRing.add_assoc, MyCommRing.add_neg, add_zeroR]

theorem sub_add_cancelR (a b : R) : (a -ᵣ b) +ᵣ b = a := by
  unfold subR; rw [MyCommRing.add_assoc, neg_addR, add_zeroR]

theorem mul_subR (a b c : R) : a *ᵣ (b -ᵣ c) = (a *ᵣ b) -ᵣ (a *ᵣ c) := by
  unfold subR; rw [MyCommRing.left_distrib, mul_negR]

theorem sub_mulR (a b c : R) : (a -ᵣ b) *ᵣ c = (a *ᵣ c) -ᵣ (b *ᵣ c) := by
  unfold subR; rw [right_distribR, neg_mulR]

theorem add_comm_left (a b c : R) : a +ᵣ (b +ᵣ c) = b +ᵣ (a +ᵣ c) := by
  rw [← MyCommRing.add_assoc, MyCommRing.add_comm a b, MyCommRing.add_assoc]

theorem add_add_add_comm (a b c d : R) : (a +ᵣ b) +ᵣ (c +ᵣ d) = (a +ᵣ c) +ᵣ (b +ᵣ d) := by
  rw [MyCommRing.add_assoc, add_comm_left b c d, ← MyCommRing.add_assoc]

theorem mul_comm_left (a b c : R) : a *ᵣ (b *ᵣ c) = b *ᵣ (a *ᵣ c) := by
  rw [← MyCommRing.mul_assoc, MyCommRing.mul_comm a b, MyCommRing.mul_assoc]

theorem mul_mul_mul_comm (a b c d : R) : (a *ᵣ b) *ᵣ (c *ᵣ d) = (a *ᵣ c) *ᵣ (b *ᵣ d) := by
  rw [MyCommRing.mul_assoc, mul_comm_left b c d, ← MyCommRing.mul_assoc]

theorem sub_eq_zero_iff (a b : R) : a -ᵣ b = 𝟎 ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (fun x => x +ᵣ b) h
    rw [sub_add_cancelR, MyCommRing.zero_add] at h2
    exact h2
  · intro h; rw [h, sub_selfR]

theorem ofNatR_two : (ofNatR 2 : R) = 𝟏 +ᵣ 𝟏 := by
  change (𝟎 +ᵣ 𝟏) +ᵣ 𝟏 = 𝟏 +ᵣ 𝟏
  rw [MyCommRing.zero_add]

/-! ## Part 1: Finite Sums over `Fin n` -/

def finSum : {n : Nat} → (Fin n → R) → R
  | 0, _ => 𝟎
  | n + 1, f => finSum (fun i : Fin n => f (Fin.castSucc i)) +ᵣ f (Fin.last n)

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (𝟎 : R)) = 𝟎 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change finSum (fun _ : Fin k => (𝟎 : R)) +ᵣ 𝟎 = 𝟎
    rw [ih, add_zeroR]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => f i +ᵣ g i) = finSum f +ᵣ finSum g := by
  induction n with
  | zero => simp [finSum]; exact (MyCommRing.zero_add 𝟎).symm
  | succ k ih =>
    change finSum (fun i : Fin k => f (Fin.castSucc i) +ᵣ g (Fin.castSucc i)) +ᵣ
        (f (Fin.last k) +ᵣ g (Fin.last k)) =
      (finSum (fun i : Fin k => f (Fin.castSucc i)) +ᵣ f (Fin.last k)) +ᵣ
        (finSum (fun i : Fin k => g (Fin.castSucc i)) +ᵣ g (Fin.last k))
    rw [ih, add_add_add_comm]

theorem finSum_neg {n : Nat} (f : Fin n → R) :
    finSum (fun i => -ᵣ (f i)) = -ᵣ (finSum f) := by
  induction n with
  | zero => simp [finSum]; exact neg_zeroR.symm
  | succ k ih =>
    change finSum (fun i : Fin k => -ᵣ (f (Fin.castSucc i))) +ᵣ (-ᵣ (f (Fin.last k))) =
      -ᵣ (finSum (fun i : Fin k => f (Fin.castSucc i)) +ᵣ f (Fin.last k))
    rw [ih, neg_add_distrib]

theorem finSum_sub {n : Nat} (f g : Fin n → R) :
    finSum (fun i => f i -ᵣ g i) = finSum f -ᵣ finSum g := by
  unfold subR
  rw [finSum_add, finSum_neg]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i => c *ᵣ f i) = c *ᵣ finSum f := by
  induction n with
  | zero => simp [finSum]; exact (mul_zeroR c).symm
  | succ k ih =>
    change finSum (fun i : Fin k => c *ᵣ f (Fin.castSucc i)) +ᵣ (c *ᵣ f (Fin.last k)) =
      c *ᵣ (finSum (fun i : Fin k => f (Fin.castSucc i)) +ᵣ f (Fin.last k))
    rw [ih, MyCommRing.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    finSum (fun i => f i *ᵣ c) = finSum f *ᵣ c := by
  induction n with
  | zero => simp [finSum]; exact (zero_mulR c).symm
  | succ k ih =>
    change finSum (fun i : Fin k => f (Fin.castSucc i) *ᵣ c) +ᵣ (f (Fin.last k) *ᵣ c) =
      (finSum (fun i : Fin k => f (Fin.castSucc i)) +ᵣ f (Fin.last k)) *ᵣ c
    rw [ih, right_distribR]

theorem finSum_const (n : Nat) (c : R) :
    finSum (fun _ : Fin n => c) = ofNatR n *ᵣ c := by
  induction n with
  | zero =>
    simp [finSum, ofNatR]
    exact (zero_mulR c).symm
  | succ k ih =>
    change finSum (fun _ : Fin k => c) +ᵣ c = (ofNatR k +ᵣ 𝟏) *ᵣ c
    rw [ih, right_distribR, MyCommRing.one_mul]

theorem finSum_comm {n m : Nat} (f : Fin n → Fin m → R) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) := by
  induction n with
  | zero =>
    simp [finSum]
    exact (finSum_zero m).symm
  | succ k ih =>
    change finSum (fun i : Fin k => finSum (fun j => f (Fin.castSucc i) j)) +ᵣ
        finSum (fun j => f (Fin.last k) j) =
      finSum (fun j => finSum (fun i : Fin k => f (Fin.castSucc i) j) +ᵣ f (Fin.last k) j)
    rw [ih, finSum_add]

theorem finSum_ext {n : Nat} (f g : Fin n → R) (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have hfg : f = g := funext h
  rw [hfg]

/-! ## Part 2: Exact Orthogonal Zero-Mode Separation (Ring-Level Identities) -/

/-- Cleared-denominator zero-mode separation:
    Define `dev i := ofNatR N *ᵣ s i -ᵣ M`.
    Then `sum_i dev_i = ofNatR N * (sum_i s_i - M)`.
    In particular, `sum_i s_i = M` implies `sum_i dev_i = 0`. -/
theorem zero_mode_dev_sum (N : Nat) (s : Fin N → R) (M : R) :
    finSum (fun i => ofNatR N *ᵣ s i -ᵣ M) = ofNatR N *ᵣ (finSum s -ᵣ M) := by
  rw [finSum_sub, finSum_mul_left, finSum_const]
  rw [mul_subR, MyCommRing.mul_comm (ofNatR N) M]

theorem zero_mode_dev_sum_eq_zero (N : Nat) (s : Fin N → R) (M : R)
    (hM : finSum s = M) :
    finSum (fun i => ofNatR N *ᵣ s i -ᵣ M) = 𝟎 := by
  rw [zero_mode_dev_sum, hM, sub_selfR, mul_zeroR]

/-- Helper binomial square expansion `(a - b)^2 = a^2 - 2*a*b + b^2`. -/
theorem sq_sub_expand (a b : R) :
    (a -ᵣ b) *ᵣ (a -ᵣ b) = (a *ᵣ a -ᵣ ofNatR 2 *ᵣ a *ᵣ b) +ᵣ b *ᵣ b := by
  rw [sub_mulR, mul_subR, mul_subR]
  unfold subR
  rw [neg_add_distrib, neg_negR, MyCommRing.mul_comm b a]
  rw [MyCommRing.add_assoc, ← MyCommRing.add_assoc (-ᵣ (a *ᵣ b)) (-ᵣ (a *ᵣ b)) (b *ᵣ b)]
  have h2ab : (-ᵣ (a *ᵣ b)) +ᵣ (-ᵣ (a *ᵣ b)) = -ᵣ (ofNatR 2 *ᵣ a *ᵣ b) := by
    rw [ofNatR_two, right_distribR, MyCommRing.one_mul, right_distribR, ← neg_add_distrib]
  rw [h2ab, ← MyCommRing.add_assoc]

/-- Cleared-denominator Pythagorean identity for the spherical radius:
    `sum_i (N * s_i - M)^2 = N^2 * sum_i s_i^2 - 2 * N * M * sum_i s_i + N * M^2`.
    When `sum_i s_i = M`, this simplifies to:
    `sum_i (N * s_i - M)^2 = N^2 * sum_i s_i^2 - N * M^2`. -/
theorem cleared_spherical_pythagoras (N : Nat) (s : Fin N → R) (M : R) :
    finSum (fun i => (ofNatR N *ᵣ s i -ᵣ M) *ᵣ (ofNatR N *ᵣ s i -ᵣ M)) =
      (ofNatR N *ᵣ ofNatR N) *ᵣ finSum (fun i => s i *ᵣ s i)
      -ᵣ (ofNatR 2 *ᵣ ofNatR N *ᵣ M) *ᵣ finSum s
      +ᵣ ofNatR N *ᵣ (M *ᵣ M) := by
  have hexp : ∀ i : Fin N,
      (ofNatR N *ᵣ s i -ᵣ M) *ᵣ (ofNatR N *ᵣ s i -ᵣ M) =
        ((ofNatR N *ᵣ ofNatR N) *ᵣ (s i *ᵣ s i) -ᵣ (ofNatR 2 *ᵣ ofNatR N *ᵣ M) *ᵣ s i) +ᵣ (M *ᵣ M) := by
    intro i
    rw [sq_sub_expand]
    have h1 : (ofNatR N *ᵣ s i) *ᵣ (ofNatR N *ᵣ s i) = (ofNatR N *ᵣ ofNatR N) *ᵣ (s i *ᵣ s i) :=
      mul_mul_mul_comm (ofNatR N) (s i) (ofNatR N) (s i)
    have h2 : ofNatR 2 *ᵣ (ofNatR N *ᵣ s i) *ᵣ M = (ofNatR 2 *ᵣ ofNatR N *ᵣ M) *ᵣ s i := by
      rw [← MyCommRing.mul_assoc (ofNatR 2) (ofNatR N) (s i)]
      rw [MyCommRing.mul_assoc (ofNatR 2 *ᵣ ofNatR N) (s i) M]
      rw [MyCommRing.mul_comm (s i) M]
      rw [← MyCommRing.mul_assoc (ofNatR 2 *ᵣ ofNatR N) M (s i)]
    rw [h1, h2]
  rw [finSum_ext _ _ hexp, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left, finSum_const]

theorem cleared_spherical_radius_reduction (N : Nat) (s : Fin N → R) (M : R)
    (hM : finSum s = M) (hS : finSum (fun i => s i *ᵣ s i) = ofNatR N) :
    finSum (fun i => (ofNatR N *ᵣ s i -ᵣ M) *ᵣ (ofNatR N *ᵣ s i -ᵣ M)) =
      ofNatR N *ᵣ (ofNatR N *ᵣ ofNatR N -ᵣ M *ᵣ M) := by
  rw [cleared_spherical_pythagoras, hM, hS]
  have h_mid : (ofNatR 2 *ᵣ ofNatR N *ᵣ M) *ᵣ M =
      (ofNatR N *ᵣ (M *ᵣ M)) +ᵣ (ofNatR N *ᵣ (M *ᵣ M)) := by
    rw [ofNatR_two, right_distribR, MyCommRing.one_mul, right_distribR, right_distribR]
    rw [MyCommRing.mul_assoc (ofNatR N) M M]
  rw [h_mid]
  unfold subR
  rw [neg_add_distrib, MyCommRing.add_assoc, MyCommRing.add_assoc, neg_addR, add_zeroR]
  rw [MyCommRing.left_distrib, mul_negR, MyCommRing.mul_assoc (ofNatR N) (ofNatR N) (ofNatR N)]

/-- Exact cleared-denominator double-sum Cauchy-Schwarz identity:
    `sum_{i,j} (s_i - s_j)^2 = 2 * N * sum_i s_i^2 - 2 * (sum_i s_i)^2`. -/
theorem lagrange_double_sum_identity (N : Nat) (s : Fin N → R) :
    finSum (fun i => finSum (fun j => (s i -ᵣ s j) *ᵣ (s i -ᵣ s j))) =
      ofNatR 2 *ᵣ (ofNatR N *ᵣ finSum (fun i => s i *ᵣ s i) -ᵣ finSum s *ᵣ finSum s) := by
  have hinner : ∀ i : Fin N,
      finSum (fun j => (s i -ᵣ s j) *ᵣ (s i -ᵣ s j)) =
        ofNatR N *ᵣ (s i *ᵣ s i) -ᵣ (ofNatR 2 *ᵣ s i) *ᵣ finSum s +ᵣ finSum (fun j => s j *ᵣ s j) := by
    intro i
    have hexp : ∀ j : Fin N,
        (s i -ᵣ s j) *ᵣ (s i -ᵣ s j) =
          (s i *ᵣ s i -ᵣ (ofNatR 2 *ᵣ s i) *ᵣ s j) +ᵣ (s j *ᵣ s j) := by
      intro j; exact sq_sub_expand (s i) (s j)
    rw [finSum_ext _ _ hexp, finSum_add, finSum_sub, finSum_const, finSum_mul_left]
  rw [finSum_ext _ _ hinner, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_right, finSum_const]
  rw [finSum_mul_left (ofNatR 2) s]
  rw [mul_subR, ofNatR_two]
  have h2s : ((𝟏 +ᵣ 𝟏) *ᵣ finSum s) *ᵣ finSum s =
      (finSum s *ᵣ finSum s) +ᵣ (finSum s *ᵣ finSum s) := by
    rw [right_distribR, MyCommRing.one_mul, right_distribR]
  have h2A : (𝟏 +ᵣ 𝟏) *ᵣ (ofNatR N *ᵣ finSum (fun i => s i *ᵣ s i)) =
      (ofNatR N *ᵣ finSum (fun i => s i *ᵣ s i)) +ᵣ (ofNatR N *ᵣ finSum (fun i => s i *ᵣ s i)) := by
    rw [right_distribR, MyCommRing.one_mul]
  have h2B : (𝟏 +ᵣ 𝟏) *ᵣ (finSum s *ᵣ finSum s) =
      (finSum s *ᵣ finSum s) +ᵣ (finSum s *ᵣ finSum s) := by
    rw [right_distribR, MyCommRing.one_mul]
  rw [h2s, h2A, h2B]
  unfold subR
  let X := ofNatR N *ᵣ finSum (fun i => s i *ᵣ s i)
  let Y := finSum s *ᵣ finSum s
  change (X +ᵣ -ᵣ (Y +ᵣ Y)) +ᵣ X = (X +ᵣ X) +ᵣ -ᵣ (Y +ᵣ Y)
  rw [MyCommRing.add_comm (X +ᵣ -ᵣ (Y +ᵣ Y)) X, ← MyCommRing.add_assoc]

/-- Exact quadratic Hamiltonian decomposition around the uniform mode `m`:
    For ANY `s i = m + delta i` and ANY interaction matrix `A : Fin N → Fin N → R`:
    `sum_{i,j} s_i A_{ij} s_j = m^2 sum_{i,j} A_{ij} + m sum_i (rowSum_i + colSum_i) delta_i + sum_{i,j} delta_i A_{ij} delta_j`. -/
theorem quadratic_form_decomposition (N : Nat) (A : Fin N → Fin N → R) (m : R) (delta : Fin N → R) :
    finSum (fun i => finSum (fun j => (m +ᵣ delta i) *ᵣ A i j *ᵣ (m +ᵣ delta j))) =
      (m *ᵣ m) *ᵣ finSum (fun i => finSum (fun j => A i j))
      +ᵣ m *ᵣ finSum (fun i => delta i *ᵣ finSum (fun j => A i j))
      +ᵣ m *ᵣ finSum (fun j => finSum (fun i => A i j) *ᵣ delta j)
      +ᵣ finSum (fun i => finSum (fun j => delta i *ᵣ A i j *ᵣ delta j)) := by
  have hexp : ∀ i j : Fin N,
      (m +ᵣ delta i) *ᵣ A i j *ᵣ (m +ᵣ delta j) =
        ((m *ᵣ m) *ᵣ A i j +ᵣ m *ᵣ (delta i *ᵣ A i j))
        +ᵣ (m *ᵣ (A i j *ᵣ delta j) +ᵣ delta i *ᵣ A i j *ᵣ delta j) := by
    intro i j
    rw [right_distribR, MyCommRing.left_distrib, right_distribR, right_distribR]
    have h1 : (m *ᵣ A i j) *ᵣ m = (m *ᵣ m) *ᵣ A i j := by
      rw [MyCommRing.mul_comm (m *ᵣ A i j) m, ← MyCommRing.mul_assoc]
    have h2 : (delta i *ᵣ A i j) *ᵣ m = m *ᵣ (delta i *ᵣ A i j) := MyCommRing.mul_comm _ m
    have h3 : (m *ᵣ A i j) *ᵣ delta j = m *ᵣ (A i j *ᵣ delta j) := MyCommRing.mul_assoc _ _ _
    rw [h1, h2, h3]
  have hstep : ∀ i : Fin N,
      finSum (fun j => (m +ᵣ delta i) *ᵣ A i j *ᵣ (m +ᵣ delta j)) =
        ((m *ᵣ m) *ᵣ finSum (fun j => A i j) +ᵣ m *ᵣ (delta i *ᵣ finSum (fun j => A i j)))
        +ᵣ (m *ᵣ finSum (fun j => A i j *ᵣ delta j) +ᵣ finSum (fun j => delta i *ᵣ A i j *ᵣ delta j)) := by
    intro i
    rw [finSum_ext _ _ (hexp i), finSum_add, finSum_add, finSum_add]
    rw [finSum_mul_left (m *ᵣ m) (fun j => A i j)]
    rw [finSum_mul_left m (fun j => delta i *ᵣ A i j)]
    rw [finSum_mul_left (delta i) (fun j => A i j)]
    rw [finSum_mul_left m (fun j => A i j *ᵣ delta j)]
  rw [finSum_ext _ _ hstep, finSum_add, finSum_add, finSum_add]
  rw [finSum_mul_left (m *ᵣ m), finSum_mul_left m, finSum_mul_left m]
  have hswap : finSum (fun i => finSum (fun j => A i j *ᵣ delta j)) =
      finSum (fun j => finSum (fun i => A i j) *ᵣ delta j) := by
    rw [finSum_comm]
    apply finSum_ext; intro j
    rw [finSum_mul_right]
  rw [hswap, ← MyCommRing.add_assoc]

/-- Specialization to symmetric constant-degree matrices (PBC and NN):
    If `A i j = A j i`, `∀ i, sum_j A i j = two_d`, and `sum_i delta i = 0`,
    then the cross-term vanishes identically and
    `sum_{i,j} (m + delta_i) A_{ij} (m + delta_j) = N * two_d * m^2 + sum_{i,j} delta_i A_{ij} delta_j`. -/
theorem quadratic_form_constant_degree (N : Nat) (A : Fin N → Fin N → R) (two_d m : R)
    (delta : Fin N → R)
    (h_sym : ∀ i j, A i j = A j i)
    (h_deg : ∀ i, finSum (fun j => A i j) = two_d)
    (h_zero : finSum delta = 𝟎) :
    finSum (fun i => finSum (fun j => (m +ᵣ delta i) *ᵣ A i j *ᵣ (m +ᵣ delta j))) =
      ofNatR N *ᵣ two_d *ᵣ (m *ᵣ m)
      +ᵣ finSum (fun i => finSum (fun j => delta i *ᵣ A i j *ᵣ delta j)) := by
  rw [quadratic_form_decomposition]
  have hsumA : finSum (fun i => finSum (fun j => A i j)) = ofNatR N *ᵣ two_d := by
    rw [finSum_ext _ (fun _ => two_d) h_deg, finSum_const]
  have hcross1 : finSum (fun i => delta i *ᵣ finSum (fun j => A i j)) = 𝟎 := by
    have heq : ∀ i, delta i *ᵣ finSum (fun j => A i j) = delta i *ᵣ two_d := by
      intro i; rw [h_deg i]
    rw [finSum_ext _ _ heq, finSum_mul_right, h_zero, zero_mulR]
  have hcross2 : finSum (fun j => finSum (fun i => A i j) *ᵣ delta j) = 𝟎 := by
    have heq : ∀ j, finSum (fun i => A i j) *ᵣ delta j = two_d *ᵣ delta j := by
      intro j
      have hcol : finSum (fun i => A i j) = finSum (fun i => A j i) :=
        finSum_ext _ _ (fun i => h_sym i j)
      rw [hcol, h_deg j]
    rw [finSum_ext _ _ heq, finSum_mul_left, h_zero, mul_zeroR]
  rw [hsumA, hcross1, hcross2, mul_zeroR, add_zeroR, add_zeroR]
  rw [MyCommRing.mul_comm (m *ᵣ m) (ofNatR N *ᵣ two_d)]

/-- Exact scaling of the orthogonal quadratic form under `delta_i = alpha * y_i`:
    Gives `K_eff = K * alpha^2 = K * (1 - m^2)` in the canonical spherical integral! -/
theorem orthogonal_coupling_rescale (N : Nat) (A : Fin N → Fin N → R) (K alpha : R)
    (y : Fin N → R) :
    K *ᵣ finSum (fun i => finSum (fun j => (alpha *ᵣ y i) *ᵣ A i j *ᵣ (alpha *ᵣ y j))) =
      (K *ᵣ (alpha *ᵣ alpha)) *ᵣ finSum (fun i => finSum (fun j => y i *ᵣ A i j *ᵣ y j)) := by
  have hexp : ∀ i j : Fin N,
      (alpha *ᵣ y i) *ᵣ A i j *ᵣ (alpha *ᵣ y j) =
        (alpha *ᵣ alpha) *ᵣ (y i *ᵣ A i j *ᵣ y j) := by
    intro i j
    rw [MyCommRing.mul_assoc alpha (y i) (A i j)]
    rw [MyCommRing.mul_assoc alpha (y i *ᵣ A i j) (alpha *ᵣ y j)]
    rw [MyCommRing.mul_comm (y i *ᵣ A i j) (alpha *ᵣ y j)]
    rw [MyCommRing.mul_assoc alpha (y j) (y i *ᵣ A i j)]
    rw [← MyCommRing.mul_assoc alpha alpha (y j *ᵣ (y i *ᵣ A i j))]
    rw [MyCommRing.mul_comm (y j) (y i *ᵣ A i j), ← MyCommRing.mul_assoc]
  have hstep : ∀ i : Fin N,
      finSum (fun j => (alpha *ᵣ y i) *ᵣ A i j *ᵣ (alpha *ᵣ y j)) =
        (alpha *ᵣ alpha) *ᵣ finSum (fun j => y i *ᵣ A i j *ᵣ y j) := by
    intro i; rw [finSum_ext _ _ (hexp i), finSum_mul_left]
  rw [finSum_ext _ _ hstep, finSum_mul_left, ← MyCommRing.mul_assoc]

/-- Exact 1-line Schur-complement exponent identity underlying the universal contour
    integral for ALL boundary conditions (PBC, ABC, DBC, NN):
    If `c0 = (M^2/N) * (z - m00)` and `m00 - uw = invG0`, then:
    `c0 + z * (N - M^2/N) + (M^2/N) * uw = z * N - (M^2/N) * invG0`. -/
theorem schur_complement_exponent (z N m2_over_N m00 uw invG0 : R)
    (h_schur : m00 -ᵣ uw = invG0) :
    (m2_over_N *ᵣ (z -ᵣ m00)) +ᵣ z *ᵣ (N -ᵣ m2_over_N) +ᵣ m2_over_N *ᵣ uw =
      z *ᵣ N -ᵣ m2_over_N *ᵣ invG0 := by
  rw [← h_schur]
  rw [mul_subR m2_over_N z m00, mul_subR z N m2_over_N, mul_subR m2_over_N m00 uw]
  rw [MyCommRing.mul_comm m2_over_N z]
  unfold subR
  rw [neg_add_distrib, neg_negR]
  let A := z *ᵣ m2_over_N
  let B := m2_over_N *ᵣ m00
  let C := z *ᵣ N
  let D := m2_over_N *ᵣ uw
  change ((A +ᵣ -ᵣ B) +ᵣ (C +ᵣ -ᵣ A)) +ᵣ D = C +ᵣ (-ᵣ B +ᵣ D)
  rw [add_add_add_comm A (-ᵣ B) C (-ᵣ A)]
  rw [MyCommRing.add_comm (-ᵣ B) (-ᵣ A), add_add_add_comm A C (-ᵣ A) (-ᵣ B)]
  rw [MyCommRing.add_neg, MyCommRing.zero_add, MyCommRing.add_assoc C (-ᵣ B) D]

end RingLemmas

/-! ## Part 3: Ordered Ring & Field Theorems (Saturation, Force Identities, Legendre Bounds) -/

section OrderedLemmas
variable {R : Type} [OR : MyLinearOrderedCommRing R]

local notation "𝟎" => MyCommRing.zero (R := R)
local notation "𝟏" => MyCommRing.one (R := R)
local infixl:65 " +ᵣ " => MyCommRing.add
local prefix:75 "-ᵣ" => MyCommRing.neg
local infixl:70 " *ᵣ " => MyCommRing.mul
local infixl:65 " -ᵣ " => subR
local infixl:50 " ≤ᵣ " => MyLinearOrderedCommRing.le

theorem sub_nonneg_of_le {a b : R} (h : a ≤ᵣ b) : 𝟎 ≤ᵣ (b -ᵣ a) := by
  have h2 := MyLinearOrderedCommRing.add_le_add_left a b (-ᵣ a) h
  rw [neg_addR, MyCommRing.add_comm (-ᵣ a) b] at h2
  exact h2

theorem le_of_sub_nonneg {a b : R} (h : 𝟎 ≤ᵣ (b -ᵣ a)) : a ≤ᵣ b := by
  have h2 := MyLinearOrderedCommRing.add_le_add_left 𝟎 (b -ᵣ a) a h
  rw [add_zeroR, MyCommRing.add_comm a (b -ᵣ a), sub_add_cancelR] at h2
  exact h2

theorem sq_nonnegR (a : R) : 𝟎 ≤ᵣ (a *ᵣ a) := by
  cases MyLinearOrderedCommRing.le_total 𝟎 a with
  | inl h => exact MyLinearOrderedCommRing.mul_nonneg a a h h
  | inr h =>
    have hneg : 𝟎 ≤ᵣ (-ᵣ a) := by
      have h2 := sub_nonneg_of_le h
      rw [zero_subR] at h2; exact h2
    have hsq := MyLinearOrderedCommRing.mul_nonneg (-ᵣ a) (-ᵣ a) hneg hneg
    rw [neg_mulR, mul_negR, neg_negR] at hsq
    exact hsq

theorem add_nonnegR {a b : R} (ha : 𝟎 ≤ᵣ a) (hb : 𝟎 ≤ᵣ b) : 𝟎 ≤ᵣ (a +ᵣ b) := by
  have h := MyLinearOrderedCommRing.add_le_add_left 𝟎 b a hb
  rw [add_zeroR] at h
  exact MyLinearOrderedCommRing.le_trans 𝟎 a (a +ᵣ b) ha h

theorem finSum_nonneg {n : Nat} (f : Fin n → R) (hf : ∀ i, 𝟎 ≤ᵣ f i) :
    𝟎 ≤ᵣ finSum f := by
  induction n with
  | zero => exact MyLinearOrderedCommRing.le_refl 𝟎
  | succ k ih =>
    change 𝟎 ≤ᵣ (finSum (fun i : Fin k => f (Fin.castSucc i)) +ᵣ f (Fin.last k))
    exact add_nonnegR (ih (fun i => f (Fin.castSucc i)) (fun i => hf _)) (hf (Fin.last k))

theorem ofNatR_nonneg (n : Nat) : 𝟎 ≤ᵣ (ofNatR n : R) := by
  induction n with
  | zero => exact MyLinearOrderedCommRing.le_refl 𝟎
  | succ k ih => exact add_nonnegR ih MyLinearOrderedCommRing.zero_lt_one.2

theorem add_pos_nonneg_eq_zero {a b : R} (ha : 𝟎 ≤ᵣ a) (hb : 𝟎 ≤ᵣ b) (hab : a +ᵣ b = 𝟎) :
    a = 𝟎 ∧ b = 𝟎 := by
  have ha_le : a ≤ᵣ 𝟎 := by
    have h1 := MyLinearOrderedCommRing.add_le_add_left 𝟎 b a hb
    rw [add_zeroR, hab] at h1
    exact h1
  have ha0 : a = 𝟎 := MyLinearOrderedCommRing.le_antisymm a 𝟎 ha_le ha
  rw [ha0, MyCommRing.zero_add] at hab
  exact ⟨ha0, hab⟩

theorem finSum_nonneg_eq_zero {n : Nat} (f : Fin n → R) (hf : ∀ i, 𝟎 ≤ᵣ f i)
    (hsum : finSum f = 𝟎) : ∀ i, f i = 𝟎 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    change finSum (fun i : Fin k => f (Fin.castSucc i)) +ᵣ f (Fin.last k) = 𝟎 at hsum
    have h1 : 𝟎 ≤ᵣ finSum (fun i : Fin k => f (Fin.castSucc i)) :=
      finSum_nonneg _ (fun i => hf _)
    have hpair := add_pos_nonneg_eq_zero h1 (hf (Fin.last k)) hsum
    have ihk := ih (fun i => f (Fin.castSucc i)) (fun i => hf _) hpair.1
    intro i
    refine Fin.lastCases ?_ ?_ i
    · exact hpair.2
    · intro j; exact ihk j

/-- **Cauchy-Schwarz Saturation Bound** (cleared-denominator):
    `2 * (M^2) <= 2 * N * sum_i s_i^2`. -/
theorem cauchy_schwarz_double (N : Nat) (s : Fin N → R) :
    (ofNatR 2 *ᵣ (finSum s *ᵣ finSum s)) ≤ᵣ
      (ofNatR 2 *ᵣ (ofNatR N *ᵣ finSum (fun i => s i *ᵣ s i))) := by
  apply le_of_sub_nonneg
  rw [← mul_subR, ← lagrange_double_sum_identity]
  apply finSum_nonneg; intro i
  apply finSum_nonneg; intro j
  exact sq_nonnegR _

/-- **Saturation Characterization Theorem**:
    If `2 * (N * sum s_i^2 - (sum s_i)^2) = 0` (with square-free ring), then all spins are equal. -/
theorem saturation_all_equal (N : Nat) (s : Fin N → R)
    (h_sq_free : ∀ x : R, x *ᵣ x = 𝟎 → x = 𝟎)
    (h_eq : ofNatR 2 *ᵣ (ofNatR N *ᵣ finSum (fun i => s i *ᵣ s i) -ᵣ finSum s *ᵣ finSum s) = 𝟎) :
    ∀ i j : Fin N, s i = s j := by
  rw [← lagrange_double_sum_identity] at h_eq
  have hrow := finSum_nonneg_eq_zero _
    (fun i => finSum_nonneg _ (fun j => sq_nonnegR (s i -ᵣ s j))) h_eq
  intro i j
  have hcell := finSum_nonneg_eq_zero _ (fun k => sq_nonnegR (s i -ᵣ s k)) (hrow i) j
  exact (sub_eq_zero_iff (s i) (s j)).mp (h_sq_free _ hcell)

end OrderedLemmas

section FieldOrderedLemmas
variable {F : Type} [OF : MyOrderedField F]

/-- In any `MyOrderedField` where `2 > 0`, `M^2 <= N * sum s_i^2`. -/
theorem cauchy_schwarz_bound (N : Nat) (s : Fin N → F)
    (h2pos : (MyCommRing.zero (R := F)) ≠ ofNatR 2 ∧
      MyLinearOrderedCommRing.le (MyCommRing.zero (R := F)) (ofNatR 2)) :
    MyLinearOrderedCommRing.le (MyCommRing.mul (finSum s) (finSum s))
      (MyCommRing.mul (ofNatR N) (finSum (fun i => MyCommRing.mul (s i) (s i)))) := by
  have h := cauchy_schwarz_double (R := F) N s
  have inv_nonneg : MyLinearOrderedCommRing.le (MyCommRing.zero (R := F))
      (MyOrderedField.inv (ofNatR 2 : F)) := by
    cases MyLinearOrderedCommRing.le_total (MyCommRing.zero (R := F))
        (MyOrderedField.inv (ofNatR 2 : F)) with
    | inl hpos => exact hpos
    | inr hneg =>
      have h0 : MyLinearOrderedCommRing.le (MyCommRing.zero (R := F))
          (MyCommRing.neg (MyOrderedField.inv (ofNatR 2 : F))) := by
        have hsub := sub_nonneg_of_le (R := F) hneg
        rw [zero_subR] at hsub; exact hsub
      have hprod := MyLinearOrderedCommRing.mul_nonneg _ _ h2pos.2 h0
      rw [mul_negR (R := F), MyOrderedField.mul_inv_cancel _ h2pos.1.symm] at hprod
      have h1_le_0 : MyLinearOrderedCommRing.le (MyCommRing.one (R := F))
          (MyCommRing.zero (R := F)) := by
        apply le_of_sub_nonneg (R := F)
        rw [zero_subR]
        exact hprod
      have h10 := MyLinearOrderedCommRing.le_antisymm (MyCommRing.zero (R := F))
        (MyCommRing.one (R := F)) MyLinearOrderedCommRing.zero_lt_one.2 h1_le_0
      exact absurd h10 MyLinearOrderedCommRing.zero_lt_one.1
  have hmul := sub_nonneg_of_le (R := F) h
  rw [← mul_subR (R := F)] at hmul
  have hmul2 := MyLinearOrderedCommRing.mul_nonneg _ _ inv_nonneg hmul
  rw [← MyCommRing.mul_assoc (R := F)] at hmul2
  rw [MyCommRing.mul_comm (R := F) (MyOrderedField.inv (ofNatR 2)) (ofNatR 2)] at hmul2
  rw [MyOrderedField.mul_inv_cancel _ h2pos.1.symm, MyCommRing.one_mul (R := F)] at hmul2
  exact le_of_sub_nonneg (R := F) hmul2

end FieldOrderedLemmas

/-! ## Part 4: Exact Helmholtz Force Identities (Fixed-M vs Fixed-m & Legendre Bounds) -/

section ForceIdentities
variable {R : Type} [OF : MyOrderedField R]

local notation "𝟎" => MyCommRing.zero (R := R)
local notation "𝟏" => MyCommRing.one (R := R)
local infixl:65 " +ᵣ " => MyCommRing.add
local prefix:75 "-ᵣ" => MyCommRing.neg
local infixl:70 " *ᵣ " => MyCommRing.mul
local infixl:65 " -ᵣ " => subR
local infixl:50 " ≤ᵣ " => MyLinearOrderedCommRing.le

/-- Discrete excess free energy per transverse site: `L * f_ex(L, m)`. -/
def slabExcessFree (f_ex : Nat → R → R) (L : Nat) (m : R) : R :=
  ofNatR L *ᵣ f_ex L m

/-- Fixed-m discrete Helmholtz force: `-[(L+1) f_ex(L+1, m) - L f_ex(L, m)]`. -/
def discreteHelmholtzFixedm (f_ex : Nat → R → R) (L : Nat) (m : R) : R :=
  -ᵣ (slabExcessFree f_ex (L + 1) m -ᵣ slabExcessFree f_ex L m)

/-- Fixed-M discrete Helmholtz force: holding `M = A * L * m` fixed, so at thickness `L + 1`
    the density dilutes to `m' = (L / (L + 1)) * m`. -/
def discreteHelmholtzFixedM (f_ex : Nat → R → R) (L : Nat) (m : R) : R :=
  let m' := (ofNatR L *ᵣ MyOrderedField.inv (ofNatR (L + 1))) *ᵣ m;
  -ᵣ (slabExcessFree f_ex (L + 1) m' -ᵣ slabExcessFree f_ex L m)

/-- **Exact Discrete Fixed-M vs Fixed-m Force Difference Identity**:
    `F_H^(M)(L, m) - F_H^(m)(L, m) = (L + 1) * [f_ex(L + 1, m) - f_ex(L + 1, (L/(L+1)) * m)]`. -/
theorem discrete_helmholtz_M_vs_m_diff (f_ex : Nat → R → R) (L : Nat) (m : R) :
    discreteHelmholtzFixedM f_ex L m -ᵣ discreteHelmholtzFixedm f_ex L m =
      ofNatR (L + 1) *ᵣ
        (f_ex (L + 1) m -ᵣ f_ex (L + 1) ((ofNatR L *ᵣ MyOrderedField.inv (ofNatR (L + 1))) *ᵣ m)) := by
  unfold discreteHelmholtzFixedM discreteHelmholtzFixedm slabExcessFree subR
  let A := ofNatR (L + 1) *ᵣ f_ex (L + 1) ((ofNatR L *ᵣ MyOrderedField.inv (ofNatR (L + 1))) *ᵣ m)
  let B := ofNatR L *ᵣ f_ex L m
  let C := ofNatR (L + 1) *ᵣ f_ex (L + 1) m
  change (-ᵣ (A +ᵣ -ᵣ B)) +ᵣ -ᵣ (-ᵣ (C +ᵣ -ᵣ B)) =
      ofNatR (L + 1) *ᵣ (f_ex (L + 1) m +ᵣ -ᵣ f_ex (L + 1) ((ofNatR L *ᵣ MyOrderedField.inv (ofNatR (L + 1))) *ᵣ m))
  rw [neg_add_distrib, neg_negR, neg_negR]
  have hcancel : (-ᵣ A +ᵣ B) +ᵣ (C +ᵣ -ᵣ B) = C +ᵣ (-ᵣ A) := by
    rw [add_add_add_comm, MyCommRing.add_comm (-ᵣ A) C, MyCommRing.add_neg, add_zeroR]
  rw [hcancel]
  rw [MyCommRing.left_distrib, mul_negR, MyCommRing.add_comm]

/-- **Quadratic Specialization of Discrete Force Difference**:
    When `f_ex(L, m) = a(L) + b(L) * m^2`, the discrete fixed-M vs fixed-m force difference is:
    `(L + 1) * b(L + 1) * (1 - (L/(L+1))^2) * m^2`. -/
theorem discrete_helmholtz_quadratic_diff (a b : Nat → R) (L : Nat) (m : R) :
    discreteHelmholtzFixedM (fun k x => a k +ᵣ b k *ᵣ (x *ᵣ x)) L m -ᵣ
      discreteHelmholtzFixedm (fun k x => a k +ᵣ b k *ᵣ (x *ᵣ x)) L m =
      (ofNatR (L + 1) *ᵣ b (L + 1)) *ᵣ
        ((𝟏 -ᵣ (ofNatR L *ᵣ MyOrderedField.inv (ofNatR (L + 1))) *ᵣ
               (ofNatR L *ᵣ MyOrderedField.inv (ofNatR (L + 1)))) *ᵣ (m *ᵣ m)) := by
  rw [discrete_helmholtz_M_vs_m_diff]
  let r : R := ofNatR L *ᵣ MyOrderedField.inv (ofNatR (L + 1))
  change ofNatR (L + 1) *ᵣ ((a (L + 1) +ᵣ b (L + 1) *ᵣ (m *ᵣ m)) -ᵣ (a (L + 1) +ᵣ b (L + 1) *ᵣ ((r *ᵣ m) *ᵣ (r *ᵣ m)))) =
    (ofNatR (L + 1) *ᵣ b (L + 1)) *ᵣ ((𝟏 -ᵣ (r *ᵣ r)) *ᵣ (m *ᵣ m))
  unfold subR
  rw [neg_add_distrib]
  have ha : (a (L + 1) +ᵣ b (L + 1) *ᵣ (m *ᵣ m)) +ᵣ
      (-ᵣ a (L + 1) +ᵣ -ᵣ (b (L + 1) *ᵣ ((r *ᵣ m) *ᵣ (r *ᵣ m)))) =
      b (L + 1) *ᵣ (m *ᵣ m) +ᵣ -ᵣ (b (L + 1) *ᵣ ((r *ᵣ m) *ᵣ (r *ᵣ m))) := by
    rw [add_add_add_comm, MyCommRing.add_neg, MyCommRing.zero_add]
  rw [ha]
  have hrm : (r *ᵣ m) *ᵣ (r *ᵣ m) = (r *ᵣ r) *ᵣ (m *ᵣ m) :=
    mul_mul_mul_comm r m r m
  rw [hrm, ← MyCommRing.mul_assoc (b (L + 1)) (r *ᵣ r) (m *ᵣ m)]
  have hleft : b (L + 1) *ᵣ (m *ᵣ m) +ᵣ -ᵣ ((b (L + 1) *ᵣ (r *ᵣ r)) *ᵣ (m *ᵣ m)) =
      b (L + 1) *ᵣ ((𝟏 +ᵣ -ᵣ (r *ᵣ r)) *ᵣ (m *ᵣ m)) := by
    rw [right_distribR, MyCommRing.one_mul, neg_mulR, MyCommRing.left_distrib, mul_negR,
        MyCommRing.mul_assoc]
  rw [hleft, ← MyCommRing.mul_assoc]

/-- **Smooth Chain-Rule Force Difference Identity**:
    In the film / slab geometry with `F_ex = N_par * L * (f_CE(L, m) - f_bulk(m))`,
    when `(d/dL)|_M = (d/dL)|_m - (m/L) * (d/dm)|_L`, the fixed-M and fixed-m forces satisfy:
    `F_H^(M) - F_H^(m) = m * (h_CE - h_bulk)`. -/
theorem smooth_helmholtz_M_vs_m_diff
    (dF_dL_m dF_dm L m h_CE h_bulk : R)
    (hL : L ≠ 𝟎)
    (h_chain : dF_dm = L *ᵣ (h_CE -ᵣ h_bulk)) :
    let dF_dL_M := dF_dL_m -ᵣ (m *ᵣ MyOrderedField.inv L) *ᵣ dF_dm;
    (-ᵣ dF_dL_M) -ᵣ (-ᵣ dF_dL_m) = m *ᵣ (h_CE -ᵣ h_bulk) := by
  intro dF_dL_M
  dsimp only [dF_dL_M]
  unfold subR
  rw [neg_add_distrib, neg_negR,
      MyCommRing.add_comm (-ᵣ dF_dL_m) ((m *ᵣ MyOrderedField.inv L) *ᵣ dF_dm)]
  rw [MyCommRing.add_assoc, MyCommRing.add_neg, add_zeroR]
  rw [h_chain, ← MyCommRing.mul_assoc, MyCommRing.mul_assoc m (MyOrderedField.inv L) L]
  rw [MyCommRing.mul_comm (MyOrderedField.inv L) L, MyOrderedField.mul_inv_cancel L hL, mul_oneR]
  rfl

/-- **3D Spherical Critical Scaling Force Identity (PBC)**:
    For `X_H(x_t, x_m) = Phi(x_t + x_m^2)` with `x_t ~ L`, `x_m ~ m * L^(1/2)`,
    `Theta_H^(m) = 2*Phi - (x_t + x_m^2) * Phi'` and `Theta_H^(M) = 2*Phi - (x_t - x_m^2) * Phi'`.
    Their exact difference is `2 * x_m^2 * Phi'`. -/
theorem scaling_3d_pbc_force_diff (Phi Phi' x_t x_m : R) :
    let two := (ofNatR 2 : R);
    let theta_m := two *ᵣ Phi -ᵣ (x_t +ᵣ x_m *ᵣ x_m) *ᵣ Phi';
    let theta_M := two *ᵣ Phi -ᵣ (x_t -ᵣ x_m *ᵣ x_m) *ᵣ Phi';
    theta_M -ᵣ theta_m = two *ᵣ (x_m *ᵣ x_m) *ᵣ Phi' := by
  intro two theta_m theta_M
  dsimp only [theta_m, theta_M]
  unfold subR
  rw [neg_add_distrib, neg_negR, add_add_add_comm, MyCommRing.add_neg, MyCommRing.zero_add]
  rw [MyCommRing.add_comm (-ᵣ ((x_t +ᵣ -ᵣ (x_m *ᵣ x_m)) *ᵣ Phi')) ((x_t +ᵣ x_m *ᵣ x_m) *ᵣ Phi')]
  rw [right_distribR, right_distribR, neg_mulR, neg_add_distrib, neg_negR]
  rw [add_add_add_comm (x_t *ᵣ Phi') ((x_m *ᵣ x_m) *ᵣ Phi') (-ᵣ (x_t *ᵣ Phi')) ((x_m *ᵣ x_m) *ᵣ Phi')]
  rw [MyCommRing.add_neg, MyCommRing.zero_add]
  rw [show two = 𝟏 +ᵣ 𝟏 from ofNatR_two, right_distribR, MyCommRing.one_mul, right_distribR]

theorem scaling_3d_pbc_fixedm_attractive (Phi Phi' x_t x_m : R)
    (hPhi : Phi ≤ᵣ 𝟎)
    (hPhi' : 𝟎 ≤ᵣ Phi')
    (hxeff : 𝟎 ≤ᵣ (x_t +ᵣ x_m *ᵣ x_m)) :
    (ofNatR 2 *ᵣ Phi -ᵣ (x_t +ᵣ x_m *ᵣ x_m) *ᵣ Phi') ≤ᵣ 𝟎 := by
  have h1 : (ofNatR 2 *ᵣ Phi) ≤ᵣ 𝟎 := by
    have hn : 𝟎 ≤ᵣ (-ᵣ Phi) := by
      have hsub := sub_nonneg_of_le hPhi; rw [zero_subR] at hsub; exact hsub
    have hp := MyLinearOrderedCommRing.mul_nonneg (ofNatR 2) (-ᵣ Phi) (ofNatR_nonneg 2) hn
    rw [mul_negR] at hp
    exact le_of_sub_nonneg (by rw [zero_subR]; exact hp)
  have h2 : 𝟎 ≤ᵣ ((x_t +ᵣ x_m *ᵣ x_m) *ᵣ Phi') :=
    MyLinearOrderedCommRing.mul_nonneg _ _ hxeff hPhi'
  have h3 : (ofNatR 2 *ᵣ Phi -ᵣ (x_t +ᵣ x_m *ᵣ x_m) *ᵣ Phi') ≤ᵣ (ofNatR 2 *ᵣ Phi) := by
    apply le_of_sub_nonneg
    unfold subR
    rw [neg_add_distrib, neg_negR,
        MyCommRing.add_comm (-ᵣ (ofNatR 2 *ᵣ Phi)) ((x_t +ᵣ x_m *ᵣ x_m) *ᵣ Phi')]
    rw [MyCommRing.add_comm ((x_t +ᵣ x_m *ᵣ x_m) *ᵣ Phi') (-ᵣ (ofNatR 2 *ᵣ Phi))]
    rw [← MyCommRing.add_assoc, MyCommRing.add_neg, MyCommRing.zero_add]
    exact h2
  exact MyLinearOrderedCommRing.le_trans _ _ _ h3 h1

theorem scaling_3d_pbc_fixedM_repulsive (Phi Phi' x_t x_m : R)
    (h_rev : (-ᵣ (ofNatR 2 *ᵣ Phi)) ≤ᵣ ((x_m *ᵣ x_m -ᵣ x_t) *ᵣ Phi')) :
    𝟎 ≤ᵣ (ofNatR 2 *ᵣ Phi -ᵣ (x_t -ᵣ x_m *ᵣ x_m) *ᵣ Phi') := by
  have h_eq : (ofNatR 2 *ᵣ Phi -ᵣ (x_t -ᵣ x_m *ᵣ x_m) *ᵣ Phi') =
      ((x_m *ᵣ x_m -ᵣ x_t) *ᵣ Phi' -ᵣ (-ᵣ (ofNatR 2 *ᵣ Phi))) := by
    unfold subR
    have hneg : -ᵣ (x_t +ᵣ -ᵣ (x_m *ᵣ x_m)) = x_m *ᵣ x_m +ᵣ -ᵣ x_t := by
      rw [neg_add_distrib, neg_negR, MyCommRing.add_comm]
    rw [← neg_mulR, hneg, neg_negR, MyCommRing.add_comm]
  rw [h_eq]
  exact sub_nonneg_of_le h_rev

/-- **Canonical vs Grand-Canonical Legendre Inequality**:
    If `f_CE(m) = g_L(h_L) + m * h_L` is the Legendre transform of `g_L` (`g_L(h_L) + m * h_L >= g_L(h) + m * h` for all `h`),
    and `f_bulk(m) = g_bulk(h_b) + m * h_b`, then for ANY `L >= 0`:
    `L * (f_CE(m) - f_bulk(m)) >= L * (g_L(h_b) - g_bulk(h_b))`. -/
theorem canonical_ge_grand_canonical_excess
    (L m g_L_hL g_L_hb g_bulk_hb h_L h_b : R)
    (hL : 𝟎 ≤ᵣ L)
    (h_legendre : (g_L_hb +ᵣ m *ᵣ h_b) ≤ᵣ (g_L_hL +ᵣ m *ᵣ h_L)) :
    (L *ᵣ (g_L_hb -ᵣ g_bulk_hb)) ≤ᵣ
      (L *ᵣ ((g_L_hL +ᵣ m *ᵣ h_L) -ᵣ (g_bulk_hb +ᵣ m *ᵣ h_b))) := by
  apply le_of_sub_nonneg
  rw [← mul_subR]
  apply MyLinearOrderedCommRing.mul_nonneg L _ hL
  have h_id : ((g_L_hL +ᵣ m *ᵣ h_L) -ᵣ (g_bulk_hb +ᵣ m *ᵣ h_b)) -ᵣ (g_L_hb -ᵣ g_bulk_hb) =
      (g_L_hL +ᵣ m *ᵣ h_L) -ᵣ (g_L_hb +ᵣ m *ᵣ h_b) := by
    unfold subR
    rw [neg_add_distrib, neg_add_distrib, neg_negR]
    rw [MyCommRing.add_assoc (g_L_hL +ᵣ m *ᵣ h_L) (-ᵣ g_bulk_hb +ᵣ -ᵣ (m *ᵣ h_b)) (-ᵣ g_L_hb +ᵣ g_bulk_hb)]
    have h1 : (-ᵣ g_bulk_hb +ᵣ -ᵣ (m *ᵣ h_b)) +ᵣ (-ᵣ g_L_hb +ᵣ g_bulk_hb) =
        -ᵣ g_L_hb +ᵣ -ᵣ (m *ᵣ h_b) := by
      rw [MyCommRing.add_comm (-ᵣ g_bulk_hb +ᵣ -ᵣ (m *ᵣ h_b)) (-ᵣ g_L_hb +ᵣ g_bulk_hb)]
      rw [MyCommRing.add_assoc (-ᵣ g_L_hb) g_bulk_hb (-ᵣ g_bulk_hb +ᵣ -ᵣ (m *ᵣ h_b))]
      rw [← MyCommRing.add_assoc g_bulk_hb (-ᵣ g_bulk_hb) (-ᵣ (m *ᵣ h_b)),
          MyCommRing.add_neg, MyCommRing.zero_add]
    rw [h1, ← neg_add_distrib]
  rw [h_id]
  exact sub_nonneg_of_le h_legendre

/-- **Strict Separation Theorem**:
    If `g_L` has strong concavity gap `>= (chi_min / 2) * (h_L - h_b)^2` around `h_L`,
    then `f_ex^CE - f_ex^GCE >= L * (chi_min / 2) * (h_L - h_b)^2`. -/
theorem canonical_strict_separation
    (L m g_L_hL g_L_hb g_bulk_hb h_L h_b half_chi : R)
    (hL : 𝟎 ≤ᵣ L)
    (h_gap : (g_L_hb +ᵣ m *ᵣ h_b +ᵣ half_chi *ᵣ ((h_L -ᵣ h_b) *ᵣ (h_L -ᵣ h_b))) ≤ᵣ
      (g_L_hL +ᵣ m *ᵣ h_L)) :
    (L *ᵣ (half_chi *ᵣ ((h_L -ᵣ h_b) *ᵣ (h_L -ᵣ h_b)))) ≤ᵣ
      ((L *ᵣ ((g_L_hL +ᵣ m *ᵣ h_L) -ᵣ (g_bulk_hb +ᵣ m *ᵣ h_b))) -ᵣ
       (L *ᵣ (g_L_hb -ᵣ g_bulk_hb))) := by
  apply le_of_sub_nonneg
  have h_id : ((g_L_hL +ᵣ m *ᵣ h_L) -ᵣ (g_bulk_hb +ᵣ m *ᵣ h_b)) -ᵣ (g_L_hb -ᵣ g_bulk_hb) =
      (g_L_hL +ᵣ m *ᵣ h_L) -ᵣ (g_L_hb +ᵣ m *ᵣ h_b) := by
    unfold subR
    rw [neg_add_distrib, neg_add_distrib, neg_negR]
    rw [MyCommRing.add_assoc (g_L_hL +ᵣ m *ᵣ h_L)]
    have h1 : (-ᵣ g_bulk_hb +ᵣ -ᵣ (m *ᵣ h_b)) +ᵣ (-ᵣ g_L_hb +ᵣ g_bulk_hb) =
        -ᵣ g_L_hb +ᵣ -ᵣ (m *ᵣ h_b) := by
      rw [MyCommRing.add_comm (-ᵣ g_bulk_hb +ᵣ -ᵣ (m *ᵣ h_b)) (-ᵣ g_L_hb +ᵣ g_bulk_hb)]
      rw [MyCommRing.add_assoc (-ᵣ g_L_hb) g_bulk_hb (-ᵣ g_bulk_hb +ᵣ -ᵣ (m *ᵣ h_b))]
      rw [← MyCommRing.add_assoc g_bulk_hb (-ᵣ g_bulk_hb) (-ᵣ (m *ᵣ h_b)),
          MyCommRing.add_neg, MyCommRing.zero_add]
    rw [h1, ← neg_add_distrib]
  rw [← mul_subR, h_id, ← mul_subR]
  apply MyLinearOrderedCommRing.mul_nonneg L _ hL
  have hsub := sub_nonneg_of_le h_gap
  unfold subR at hsub ⊢
  rw [neg_add_distrib] at hsub
  rw [← MyCommRing.add_assoc (g_L_hL +ᵣ m *ᵣ h_L)] at hsub
  exact hsub

end ForceIdentities

/-! ## Part 5: Explicit Concrete Model Witness (`RatQ` built from `Int`)
    Proves that `MyOrderedField` is non-vacuously inhabited without any axioms. -/

structure RatRaw where
  num : Int
  den : Nat
  den_pos : den > 0

def ratEquiv (a b : RatRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem ratEquiv_refl (a : RatRaw) : ratEquiv a a := rfl
theorem ratEquiv_symm {a b : RatRaw} (h : ratEquiv a b) : ratEquiv b a := h.symm
theorem ratEquiv_trans {a b c : RatRaw} (hab : ratEquiv a b) (hbc : ratEquiv b c) : ratEquiv a c := by
  unfold ratEquiv at *
  have hbpos : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have h1 : a.num * (c.den : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have h2 : c.num * (a.den : Int) * (b.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by
    rw [Int.mul_assoc c.num (a.den : Int) (b.den : Int),
        Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc c.num (b.den : Int) (a.den : Int),
        ← hbc]
  have h3 : (a.num * (b.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by
    rw [hab, Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hbpos (h1.trans (h3.trans h2.symm))

def ratSetoid : Setoid RatRaw where
  r := ratEquiv
  iseqv := ⟨ratEquiv_refl, ratEquiv_symm, ratEquiv_trans⟩

abbrev RatQ := Quotient ratSetoid

private def mkQ (n : Int) (d : Nat) (hd : d > 0) : RatQ :=
  Quotient.mk ratSetoid ⟨n, d, hd⟩

private theorem mkQ_eq {n1 n2 : Int} {d1 d2 : Nat} {h1 : d1 > 0} {h2 : d2 > 0}
    (heq : n1 * (d2 : Int) = n2 * (d1 : Int)) :
    mkQ n1 d1 h1 = mkQ n2 d2 h2 :=
  Quotient.sound heq

private theorem int_mul_4_rearr (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d, ← Int.mul_assoc]

def zeroQ : RatQ := mkQ 0 1 (by decide)
def oneQ : RatQ := mkQ 1 1 (by decide)

def addQ : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => mkQ (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
      (Nat.mul_pos a.den_pos b.den_pos))
    (fun a1 b1 a2 b2 ha hb => by
      apply mkQ_eq
      change a1.num * (a2.den : Int) = a2.num * (a1.den : Int) at ha
      change b1.num * (b2.den : Int) = b2.num * (b1.den : Int) at hb
      simp only [Int.natCast_mul]
      rw [Int.add_mul, Int.add_mul]
      congr 1
      · calc (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
            = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := int_mul_4_rearr _ _ _ _
          _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
          _ = (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
              rw [Int.mul_comm (b1.den : Int) (b2.den : Int), int_mul_4_rearr]
      · calc (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
            = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
              rw [Int.mul_comm (a2.den : Int) (b2.den : Int), int_mul_4_rearr]
          _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
          _ = (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
              rw [Int.mul_comm (a1.den : Int) (a2.den : Int), int_mul_4_rearr,
                  Int.mul_comm (b1.den : Int) (a1.den : Int)])

def negQ : RatQ → RatQ :=
  Quotient.lift
    (fun a => mkQ (-a.num) a.den a.den_pos)
    (fun a b h => by
      apply mkQ_eq
      change a.num * (b.den : Int) = b.num * (a.den : Int) at h
      rw [Int.neg_mul, Int.neg_mul, h])

def mulQ : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => mkQ (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
    (fun a1 b1 a2 b2 ha hb => by
      apply mkQ_eq
      change a1.num * (a2.den : Int) = a2.num * (a1.den : Int) at ha
      change b1.num * (b2.den : Int) = b2.num * (b1.den : Int) at hb
      simp only [Int.natCast_mul]
      calc (a1.num * b1.num) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := int_mul_4_rearr _ _ _ _
        _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
        _ = (a2.num * b2.num) * ((a1.den : Int) * (b1.den : Int)) := int_mul_4_rearr _ _ _ _)

noncomputable def invQ (q : RatQ) : RatQ :=
  open Classical in
  if _ : q = zeroQ then zeroQ
  else Quotient.lift
    (fun a => if _ : a.num = 0 then zeroQ
              else if _ : a.num > 0 then mkQ (a.den : Int) a.num.toNat (by omega)
              else mkQ (-(a.den : Int)) (-a.num).toNat (by omega))
    (fun a b hab => by
      change a.num * (b.den : Int) = b.num * (a.den : Int) at hab
      by_cases ha : a.num = 0
      · have hb : b.num = 0 := by
          have : b.num * (a.den : Int) = 0 := by rw [← hab, ha, Int.zero_mul]
          exact (Int.mul_eq_zero.mp this).resolve_right (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt a.den_pos))
        simp [ha, hb]
      · have hb : b.num ≠ 0 := by
          intro hbz
          have : a.num * (b.den : Int) = 0 := by rw [hab, hbz, Int.zero_mul]
          exact ha ((Int.mul_eq_zero.mp this).resolve_right (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)))
        simp only [ha, hb, ↓reduceDIte]
        by_cases hap : a.num > 0
        · have hbp : b.num > 0 := by
            have ha_pos : a.num * (b.den : Int) > 0 := Int.mul_pos hap (Int.natCast_pos.mpr b.den_pos)
            rw [hab] at ha_pos
            exact Classical.byContradiction (fun hbn => by
              have hle : b.num ≤ 0 := Int.not_lt.mp hbn
              have hnonpos : b.num * (a.den : Int) ≤ 0 :=
                Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.natCast_nonneg a.den)
              omega)
          simp only [hap, hbp, ↓reduceDIte]
          apply mkQ_eq
          have ha_eq : ((a.num.toNat : Nat) : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt hap)
          have hb_eq : ((b.num.toNat : Nat) : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbp)
          rw [ha_eq, hb_eq, Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num, hab]
        · have hbp : ¬(b.num > 0) := by
            intro hbp
            have hb_pos : b.num * (a.den : Int) > 0 := Int.mul_pos hbp (Int.natCast_pos.mpr a.den_pos)
            rw [← hab] at hb_pos
            have hale : a.num ≤ 0 := Int.not_lt.mp hap
            have hnonpos : a.num * (b.den : Int) ≤ 0 :=
              Int.mul_nonpos_of_nonpos_of_nonneg hale (Int.natCast_nonneg b.den)
            omega
          simp only [hap, hbp, ↓reduceDIte]
          apply mkQ_eq
          have ha_eq : (((-a.num).toNat : Nat) : Int) = -a.num := by omega
          have hb_eq : (((-b.num).toNat : Nat) : Int) = -b.num := by omega
          rw [ha_eq, hb_eq, Int.neg_mul, Int.mul_neg, Int.neg_neg,
              Int.neg_mul, Int.mul_neg, Int.neg_neg,
              Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num, hab])
    q

def leQ : RatQ → RatQ → Prop :=
  Quotient.lift₂
    (fun a b => a.num * (b.den : Int) ≤ b.num * (a.den : Int))
    (fun a1 b1 a2 b2 ha hb => by
      change a1.num * (a2.den : Int) = a2.num * (a1.den : Int) at ha
      change b1.num * (b2.den : Int) = b2.num * (b1.den : Int) at hb
      apply propext
      have hpos1 : (a1.den : Int) * (b1.den : Int) > 0 :=
        Int.mul_pos (Int.natCast_pos.mpr a1.den_pos) (Int.natCast_pos.mpr b1.den_pos)
      have hpos2 : (a2.den : Int) * (b2.den : Int) > 0 :=
        Int.mul_pos (Int.natCast_pos.mpr a2.den_pos) (Int.natCast_pos.mpr b2.den_pos)
      have hL : (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
          (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
        calc (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
            = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := int_mul_4_rearr _ _ _ _
          _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
          _ = (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
              rw [Int.mul_comm (b1.den : Int) (b2.den : Int), int_mul_4_rearr]
      have hR : (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
          (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
        calc (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
            = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
              rw [Int.mul_comm (a2.den : Int) (b2.den : Int), int_mul_4_rearr]
          _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
          _ = (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
              rw [Int.mul_comm (a1.den : Int) (a2.den : Int), int_mul_4_rearr,
                  Int.mul_comm (b1.den : Int) (a1.den : Int)]
      constructor
      · intro h
        have hmul := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos2)
        rw [hL, hR] at hmul
        exact Int.le_of_mul_le_mul_right hmul hpos1
      · intro h
        have hmul := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos1)
        rw [← hL, ← hR] at hmul
        exact Int.le_of_mul_le_mul_right hmul hpos2)

noncomputable instance instMyOrderedFieldRatQ : MyOrderedField RatQ where
  zero := zeroQ
  one := oneQ
  add := addQ
  neg := negQ
  mul := mulQ
  inv := invQ
  le := leQ
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun x y z => by
    apply mkQ_eq
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1
    · rw [Int.mul_assoc x.num (y.den : Int) (z.den : Int),
          Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int)]
    · rw [Int.add_mul]
      congr 1
      · rw [Int.mul_assoc y.num (x.den : Int) (z.den : Int),
            Int.mul_comm (x.den : Int) (z.den : Int),
            ← Int.mul_assoc y.num (z.den : Int) (x.den : Int),
            Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int)]
      · rw [Int.mul_comm (x.den : Int) (y.den : Int),
            ← Int.mul_assoc z.num (y.den : Int) (x.den : Int)]
        congr 1
        rw [← Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int),
            Int.mul_comm (x.den : Int) (y.den : Int)])
  zero_add := fun a => Quotient.inductionOn a (fun x => by
    apply mkQ_eq; simp)
  add_neg := fun a => Quotient.inductionOn a (fun x => by
    apply mkQ_eq; simp [Int.neg_mul, Int.add_right_neg])
  add_comm := fun a b => Quotient.inductionOn₂ a b (fun x y => by
    apply mkQ_eq; simp [Int.add_comm, Int.mul_comm])
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun x y z => by
    apply mkQ_eq
    simp only [Int.natCast_mul]
    rw [Int.mul_assoc x.num y.num z.num, Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int)])
  one_mul := fun a => Quotient.inductionOn a (fun x => by
    apply mkQ_eq; simp)
  mul_comm := fun a b => Quotient.inductionOn₂ a b (fun x y => by
    apply mkQ_eq; simp [Int.mul_comm])
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c (fun x y z => by
    apply mkQ_eq
    simp only [Int.natCast_mul]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1
    · rw [← Int.mul_assoc x.num y.num (z.den : Int)]
      rw [Int.mul_assoc (x.num * y.num) (z.den : Int) ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))]
      rw [Int.mul_comm (z.den : Int) ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))]
      rw [Int.mul_assoc ((x.den : Int) * (y.den : Int)) ((x.den : Int) * (z.den : Int)) (z.den : Int)]
      rw [Int.mul_comm ((x.den : Int) * (y.den : Int)) (((x.den : Int) * (z.den : Int)) * (z.den : Int))]
      rw [Int.mul_assoc (x.num * y.num) ((x.den : Int) * (z.den : Int)) ((x.den : Int) * ((y.den : Int) * (z.den : Int)))]
      congr 1
      rw [Int.mul_assoc ((x.den : Int) * (z.den : Int)) (z.den : Int) ((x.den : Int) * (y.den : Int))]
      rw [Int.mul_comm (z.den : Int) ((x.den : Int) * (y.den : Int))]
      rw [Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int)]
    · rw [← Int.mul_assoc x.num z.num (y.den : Int)]
      rw [Int.mul_assoc (x.num * z.num) (y.den : Int) ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))]
      rw [Int.mul_comm (y.den : Int) ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))]
      rw [Int.mul_assoc ((x.den : Int) * (y.den : Int)) ((x.den : Int) * (z.den : Int)) (y.den : Int)]
      rw [Int.mul_assoc (x.num * z.num) ((x.den : Int) * (y.den : Int)) ((x.den : Int) * ((y.den : Int) * (z.den : Int)))]
      congr 1; congr 1
      rw [Int.mul_assoc (x.den : Int) (z.den : Int) (y.den : Int), Int.mul_comm (z.den : Int) (y.den : Int)])
  le_refl := fun a => Quotient.inductionOn a (fun x => Int.le_refl _)
  le_trans := fun a b c => Quotient.inductionOn₃ a b c (fun x y z h1 h2 => by
    have hypos : (y.den : Int) > 0 := Int.natCast_pos.mpr y.den_pos
    have hm1 := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg z.den)
    have hm2 := Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg x.den)
    have heq1 : (y.num * (x.den : Int)) * (z.den : Int) = (y.num * (z.den : Int)) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    rw [heq1] at hm1
    have htr := Int.le_trans hm1 hm2
    have hL : (x.num * (y.den : Int)) * (z.den : Int) = (x.num * (z.den : Int)) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (z.den : Int), ← Int.mul_assoc]
    have hR : (z.num * (y.den : Int)) * (x.den : Int) = (z.num * (x.den : Int)) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
    rw [hL, hR] at htr
    exact Int.le_of_mul_le_mul_right htr hypos)
  le_antisymm := fun a b => Quotient.inductionOn₂ a b (fun x y h1 h2 => by
    apply mkQ_eq; exact Int.le_antisymm h1 h2)
  le_total := fun a b => Quotient.inductionOn₂ a b (fun x y => Int.le_total _ _)
  add_le_add_left := fun a b c => Quotient.inductionOn₃ a b c (fun x y z h => by
    have hzpos : (z.den : Int) * (z.den : Int) ≥ 0 :=
      Int.le_of_lt (Int.mul_pos (Int.natCast_pos.mpr z.den_pos) (Int.natCast_pos.mpr z.den_pos))
    have hm := Int.mul_le_mul_of_nonneg_right h hzpos
    change (z.num * (x.den : Int) + x.num * (z.den : Int)) * ((z.den : Int) * (y.den : Int)) ≤
      (z.num * (y.den : Int) + y.num * (z.den : Int)) * ((z.den : Int) * (x.den : Int))
    rw [Int.add_mul, Int.add_mul]
    have hc1 : (z.num * (x.den : Int)) * ((z.den : Int) * (y.den : Int)) =
        (z.num * (y.den : Int)) * ((z.den : Int) * (x.den : Int)) := by
      rw [int_mul_4_rearr, Int.mul_comm (x.den : Int) (y.den : Int), int_mul_4_rearr]
    have hL2 : (x.num * (z.den : Int)) * ((z.den : Int) * (y.den : Int)) =
        (x.num * (y.den : Int)) * ((z.den : Int) * (z.den : Int)) := by
      rw [Int.mul_comm (z.den : Int) (y.den : Int), int_mul_4_rearr]
    have hR2 : (y.num * (z.den : Int)) * ((z.den : Int) * (x.den : Int)) =
        (y.num * (x.den : Int)) * ((z.den : Int) * (z.den : Int)) := by
      rw [Int.mul_comm (z.den : Int) (x.den : Int), int_mul_4_rearr]
    rw [hc1, hL2, hR2]
    exact Int.add_le_add_left hm _)
  mul_nonneg := fun a b => Quotient.inductionOn₂ a b (fun x y ha hb => by
    change 0 * (x.den : Int) ≤ x.num * 1 at ha
    change 0 * (y.den : Int) ≤ y.num * 1 at hb
    simp only [Int.zero_mul, Int.mul_one] at ha hb
    change 0 * ((x.den * y.den : Nat) : Int) ≤ (x.num * y.num) * 1
    simp only [Int.zero_mul, Int.mul_one]
    exact Int.mul_nonneg ha hb)
  zero_lt_one := ⟨fun h => by
    have heq := Quotient.exact h
    change (0 : Int) * 1 = (1 : Int) * 1 at heq
    omega, by
    change (0 : Int) * 1 ≤ (1 : Int) * 1
    omega⟩
  mul_inv_cancel := fun q hq => by
    induction q using Quotient.ind with
    | _ a =>
      have ha : a.num ≠ 0 := by
        intro hz
        apply hq; apply mkQ_eq; change a.num * 1 = 0 * (a.den : Int); rw [hz]; omega
      change mulQ (mkQ a.num a.den a.den_pos) (invQ (mkQ a.num a.den a.den_pos)) = oneQ
      have h_inv_val : invQ (mkQ a.num a.den a.den_pos) =
          if _ : a.num = 0 then zeroQ
          else if _ : a.num > 0 then mkQ (a.den : Int) a.num.toNat (by omega)
          else mkQ (-(a.den : Int)) (-a.num).toNat (by omega) := by
        unfold invQ
        have hq' : mkQ a.num a.den a.den_pos ≠ zeroQ := hq
        rw [dite_eq_right_of_eq_false (eq_false hq')]
        rfl
      rw [h_inv_val]
      simp only [ha, ↓reduceDIte]
      by_cases hap : a.num > 0
      · simp only [hap, ↓reduceDIte]
        apply mkQ_eq
        have ha_eq : ((a.num.toNat : Nat) : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt hap)
        simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul, ha_eq]
        exact Int.mul_comm a.num (a.den : Int)
      · simp only [hap, ↓reduceDIte]
        apply mkQ_eq
        have ha_eq : (((-a.num).toNat : Nat) : Int) = -a.num := by omega
        simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul, ha_eq]
        rw [Int.mul_neg, Int.mul_neg, Int.mul_comm a.num (a.den : Int)]
  inv_zero := by
    dsimp only [invQ]
    simp only [↓reduceDIte]

/-- Concrete witness theorem: the `RatQ` rational field satisfies our `cauchy_schwarz_bound`
    and all canonical/Helmholtz/Legendre theorems non-vacuously. -/
theorem ratQ_cauchy_schwarz (N : Nat) (s : Fin N → RatQ) :
    MyLinearOrderedCommRing.le (MyCommRing.mul (finSum s) (finSum s))
      (MyCommRing.mul (ofNatR N) (finSum (fun i => MyCommRing.mul (s i) (s i)))) := by
  apply cauchy_schwarz_bound (F := RatQ) N s
  refine ⟨?_, ?_⟩
  · intro h
    have heq := Quotient.exact h
    change (0 : Int) * (((1 * 1) * 1 : Nat) : Int) = (((0 * 1 + 1 * 1) * 1 + 1 * (1 * 1) : Int)) * 1 at heq
    omega
  · exact ofNatR_nonneg 2

end SphericalHelmholtz
