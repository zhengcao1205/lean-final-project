import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/- =========================================
   Basic Properties of Natural Numbers in Lean
========================================= -/

/- =========================================
   Basic Addition Theorems
========================================= -/

theorem add_zero_my (n : Nat) : n + 0 = n := by
  induction n with
  | zero =>
      rfl
  | succ d hd =>
      simp [hd]

theorem zero_add_my (n : Nat) : 0 + n = n := by
  rfl

theorem add_assoc_my (a b c : Nat) :
    (a + b) + c = a + (b + c) := by
  induction a with
  | zero =>
      rfl
  | succ d hd =>
      simp [hd]

theorem add_comm_my (a b : Nat) :
    a + b = b + a := by
  induction b with
  | zero =>
      simp [add_zero_my]
  | succ d hd =>
      simp [hd]

/- =========================================
   Basic Multiplication Theorems
========================================= -/

theorem mul_zero_my (n : Nat) : n * 0 = 0 := by
  induction n with
  | zero =>
      rfl
  | succ d hd =>
      simp [hd]

theorem zero_mul_my (n : Nat) : 0 * n = 0 := by
  rfl

theorem mul_one_my (n : Nat) : n * 1 = n := by
  induction n with
  | zero =>
      rfl
  | succ d hd =>
      simp [hd]

theorem one_mul_my (n : Nat) : 1 * n = n := by
  simp

theorem mul_assoc_my (a b c : Nat) :
    (a * b) * c = a * (b * c) := by
  induction a with
  | zero =>
      simp
  | succ d hd =>
      simp [hd, Nat.left_distrib]

theorem left_distrib_my (a b c : Nat) :
    a * (b + c) = a * b + a * c := by
  induction a with
  | zero =>
      simp
  | succ d hd =>
      simp [hd, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem right_distrib_my (a b c : Nat) :
    (a + b) * c = a * c + b * c := by
  induction c with
  | zero =>
      simp
  | succ d hd =>
      simp [hd, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem mul_comm_my (a b : Nat) :
    a * b = b * a := by
  induction b with
  | zero =>
      simp [mul_zero_my]
  | succ d hd =>
      simp [hd, right_distrib_my]

/- =========================================
   Inequalities
========================================= -/

theorem n_le_n_plus_one (n : Nat) :
    n ≤ n + 1 := by
  simp

theorem zero_le_all (n : Nat) :
    0 ≤ n := by
  simp

theorem add_le_add_right_my
    (a b c : Nat)
    (h : a ≤ b) :
    a + c ≤ b + c := by
  exact Nat.add_le_add_right h c

/- =========================================
   Even Numbers
========================================= -/

def Even (n : Nat) : Prop :=
  ∃ k, n = 2 * k

theorem zero_even : Even 0 := by
  use 0
  simp

theorem two_even : Even 2 := by
  use 1
  simp

theorem four_even : Even 4 := by
  use 2
  simp

theorem double_even (k : Nat) :
    Even (2 * k) := by
  use k
  rfl

theorem even_add_even
    (a b : Nat)
    (ha : Even a)
    (hb : Even b) :
    Even (a + b) := by

  rcases ha with ⟨k1, hk1⟩
  rcases hb with ⟨k2, hk2⟩

  use (k1 + k2)

  rw [hk1, hk2]

  ring

theorem even_mul_even
    (a b : Nat)
    (ha : Even a)
    (hb : Even b) :
    Even (a * b) := by

  rcases ha with ⟨k1, hk1⟩
  rcases hb with ⟨k2, hk2⟩

  use (2 * k1 * k2)

  rw [hk1, hk2]

  ring

/- =========================================
   Odd Numbers
========================================= -/

def Odd (n : Nat) : Prop :=
  ∃ k, n = 2 * k + 1

theorem one_odd : Odd 1 := by
  use 0
  simp

theorem three_odd : Odd 3 := by
  use 1
  simp

theorem odd_add_odd
    (a b : Nat)
    (ha : Odd a)
    (hb : Odd b) :
    Even (a + b) := by

  rcases ha with ⟨k1, hk1⟩
  rcases hb with ⟨k2, hk2⟩

  use (k1 + k2 + 1)

  rw [hk1, hk2]

  ring

theorem even_add_odd
    (a b : Nat)
    (ha : Even a)
    (hb : Odd b) :
    Odd (a + b) := by

  rcases ha with ⟨k1, hk1⟩
  rcases hb with ⟨k2, hk2⟩

  use (k1 + k2)

  rw [hk1, hk2]

  ring

/- =========================================
   Final Main Theorem
========================================= -/

theorem main_theorem
    (a b c : Nat)
    (ha : Even a)
    (hb : Even b)
    (hc : Even c) :
    Even (a + b + c) := by

  apply even_add_even

  apply even_add_even

  exact ha

  exact hb

  exact hc
