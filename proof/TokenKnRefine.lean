import TokenKn

open Aeneas Aeneas.Std Result apeiron_token

namespace Apeiron.TokenKn

/-- The bucket transition of one successor whose previous count is `old`. This is the arithmetic
`ContextStat::increment` is supposed to perform, independent of any integer width. -/
def histStep (n1 n2 n3 old : Nat) : Nat × Nat × Nat :=
  match old with
  | 0 => (n1 + 1, n2, n3)
  | 1 => (n1 - 1, n2 + 1, n3)
  | 2 => (n1, n2 - 1, n3 + 1)
  | _ => (n1, n2, n3)

@[simp] lemma histStep_zero (n1 n2 n3 : Nat) : histStep n1 n2 n3 0 = (n1 + 1, n2, n3) := rfl
@[simp] lemma histStep_one (n1 n2 n3 : Nat) : histStep n1 n2 n3 1 = (n1 - 1, n2 + 1, n3) := rfl
@[simp] lemma histStep_two (n1 n2 n3 : Nat) : histStep n1 n2 n3 2 = (n1, n2 - 1, n3 + 1) := rfl
lemma histStep_ge (n1 n2 n3 k : Nat) (h : 3 ≤ k) : histStep n1 n2 n3 k = (n1, n2, n3) := by
  unfold histStep
  split <;> first | rfl | omega

lemma uscalar_zero_val : (0#32#uscalar : U32).val = 0 := by decide
lemma uscalar_one_val : (1#32#uscalar : U32).val = 1 := by decide
lemma uscalar_two_val : (2#32#uscalar : U32).val = 2 := by decide

lemma u32_add_one_ok (a : U32) (h : a.val + 1 ≤ U32.max) :
    a + 1#u32 = ok (U32.ofNatCore (a.val + 1) (by scalar_tac)) := by
  show UScalar.add a 1#u32 = _
  simp only [UScalar.add]
  show UScalar.tryMk .U32 (a.val + 1) = _
  have hin : UScalar.inBounds .U32 (a.val + 1) := by
    scalar_tac
  have hck : UScalar.check_bounds .U32 (a.val + 1) = true :=
    (UScalar.check_bounds_eq_inBounds _ _).mpr hin
  simp only [UScalar.tryMk, UScalar.tryMkOpt]
  rw [dif_pos hck]
  simp only [Result.ofOption]
  rfl

lemma u32_checked_add_one_ok (a : U32) (h : a.val + 1 ≤ U32.max) :
    a.checked_add 1#u32 = some (U32.ofNatCore (a.val + 1) (by scalar_tac)) := by
  unfold U32.checked_add core.num.checked_add_UScalar
  rw [u32_add_one_ok a h]
  rfl

lemma u32_saturating_sub_one_val (a : U32) :
    (core.num.U32.saturating_sub a 1#u32).val = a.val - 1 := by
  unfold core.num.U32.saturating_sub UScalar.saturating_sub
  simp only [UScalar.val, BitVec.toNat_ofNat, UScalarTy.U32_numBits_eq]
  have h1 : (1#u32).bv.toNat = 1 := rfl
  rw [h1]
  rw [Nat.mod_eq_of_lt (by have := a.bv.isLt; omega)]
  omega

theorem increment_spec (st : token_kn.ContextStat) (count : Std.U32)
    (h1 : st.n1.val + 1 ≤ U32.max)
    (h2 : st.n2.val + 1 ≤ U32.max)
    (h3 : st.n3.val + 1 ≤ U32.max)
    (ht : st.total.val + 1 ≤ U32.max) :
    ∃ r : token_kn.ContextStat,
      token_kn.ContextStat.increment st count = ok (some r) ∧
      r.n1.val = (histStep st.n1.val st.n2.val st.n3.val count.val).1 ∧
      r.n2.val = (histStep st.n1.val st.n2.val st.n3.val count.val).2.1 ∧
      r.n3.val = (histStep st.n1.val st.n2.val st.n3.val count.val).2.2 ∧
      r.total.val = st.total.val + 1 := by
  unfold token_kn.ContextStat.increment
  split
  case h_1 =>
    rw [u32_add_one_ok st.n1 h1, u32_checked_add_one_ok st.total ht]
    simp only [bind_tc_ok, lift,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    refine ⟨{ n1 := U32.ofNatCore (st.n1.val + 1) (by scalar_tac)
              n2 := st.n2, n3 := st.n3
              total := U32.ofNatCore (st.total.val + 1) (by scalar_tac) },
            rfl, ?_, ?_, ?_, ?_⟩
    all_goals simp [U32.ofNatCore_val_eq, histStep, uscalar_zero_val]
  case h_2 =>
    rw [u32_checked_add_one_ok st.total ht, u32_add_one_ok st.n2 h2]
    simp only [bind_tc_ok, lift,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    refine ⟨{ n1 := core.num.U32.saturating_sub st.n1 1#u32
              n2 := U32.ofNatCore (st.n2.val + 1) (by scalar_tac)
              n3 := st.n3
              total := U32.ofNatCore (st.total.val + 1) (by scalar_tac) },
            rfl, ?_, ?_, ?_, ?_⟩
    · simp [u32_saturating_sub_one_val, histStep, uscalar_one_val]
    · simp [U32.ofNatCore_val_eq, histStep, uscalar_one_val]
    · simp [histStep, uscalar_one_val]
    · simp [U32.ofNatCore_val_eq]
  case h_3 =>
    rw [u32_checked_add_one_ok st.total ht, u32_add_one_ok st.n3 h3]
    simp only [bind_tc_ok, lift,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    refine ⟨{ n1 := st.n1
              n2 := core.num.U32.saturating_sub st.n2 1#u32
              n3 := U32.ofNatCore (st.n3.val + 1) (by scalar_tac)
              total := U32.ofNatCore (st.total.val + 1) (by scalar_tac) },
            rfl, ?_, ?_, ?_, ?_⟩
    · simp [histStep, uscalar_two_val]
    · simp [u32_saturating_sub_one_val, histStep, uscalar_two_val]
    · simp [U32.ofNatCore_val_eq, histStep, uscalar_two_val]
    · simp [U32.ofNatCore_val_eq]
  case h_4 =>
    rename_i _countv h0 h1' h2'
    rw [u32_checked_add_one_ok st.total ht]
    simp only [bind_tc_ok, lift,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    have h0v : count.val ≠ 0 := fun hc =>
      h0 (UScalar.eq_of_val_eq (by rw [uscalar_zero_val]; exact hc))
    have h1v : count.val ≠ 1 := fun hc =>
      h1' (UScalar.eq_of_val_eq (by rw [uscalar_one_val]; exact hc))
    have h2v : count.val ≠ 2 := fun hc =>
      h2' (UScalar.eq_of_val_eq (by rw [uscalar_two_val]; exact hc))
    have hge : 3 ≤ count.val := by
      have hb := UScalar.hBounds count
      simp only [UScalarTy.U32_numBits_eq] at hb
      omega
    refine ⟨{ n1 := st.n1, n2 := st.n2, n3 := st.n3
              total := U32.ofNatCore (st.total.val + 1) (by scalar_tac) },
            rfl, ?_, ?_, ?_, ?_⟩
    all_goals simp [U32.ofNatCore_val_eq, histStep_ge _ _ _ _ hge]

end Apeiron.TokenKn
